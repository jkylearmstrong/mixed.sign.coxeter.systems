"""Unit tests for scripts/maintenance/check_site_links.py (run on the rendered site in CI)."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("check_site_links", ROOT / "scripts" / "maintenance" / "check_site_links.py")
links = importlib.util.module_from_spec(spec)
sys.modules["check_site_links"] = links
spec.loader.exec_module(links)


def test_flags_links_outside_site_and_missing_files(tmp_path: Path):
    site = tmp_path / "_site"
    (site / "assets").mkdir(parents=True)
    (site / "assets" / "logo.png").write_bytes(b"")
    (tmp_path / "assets").mkdir()
    (site / "index.html").write_text(
        '<img src="assets/logo.png"><img src="../assets/logo.png">'
        '<a href="missing.html#x">x</a><a href="https://example.org">e</a>'
        '<a href="#top">t</a><a href="mailto:a@b.c">m</a>',
        encoding="utf-8",
    )
    problems = links.broken_links(site)
    assert problems == [
        "index.html: ../assets/logo.png points outside the published site",
        "index.html: missing.html#x does not exist",
    ]


def test_site_sources_do_not_link_outside_the_project():
    """Quarto copies only files inside website/, so ``../`` links 404 on Pages."""
    import re

    for path in [*(ROOT / "website").glob("*.qmd"), ROOT / "website" / "_quarto.yml"]:
        text = path.read_text(encoding="utf-8")
        text = re.sub(r"(?s)```\{python\}.*?```", "", text)  # code may read ../src etc.
        text = text.replace("output-dir: ../_site", "")
        text = re.sub(r"(?m)^\{\{< include \.\./\S+ >\}\}$", "", text)  # copied in at build time
        text = re.sub(r"(?m)^  - \.\./\S+\.lua$", "", text)  # a Pandoc filter, run at build time
        assert "../" not in text, f"{path.name} links outside website/"


def test_checks_pages_in_subfolders(tmp_path: Path):
    site = tmp_path / "_site"
    (site / "sub").mkdir(parents=True)
    (site / "index.html").write_text('<a href="sub/page.html">p</a>', encoding="utf-8")
    (site / "sub" / "page.html").write_text('<a href="gone.html">g</a>', encoding="utf-8")
    assert links.broken_links(site) == ["sub/page.html: gone.html does not exist"]


def test_every_navbar_page_is_rendered():
    """_quarto-web.yml has an explicit render list; a navbar page missing from it 404s."""
    import re

    config = (ROOT / "website" / "_quarto-web.yml").read_text(encoding="utf-8")
    render_block = config.split("  render:", 1)[1].split("\n\n", 1)[0]
    rendered = set(re.findall(r"-\s+(\S+\.qmd)", render_block))
    navbar = set(re.findall(r"href:\s+(\S+\.qmd)", config))
    assert navbar, "no navbar pages found"
    assert navbar <= rendered, f"navbar pages not rendered: {sorted(navbar - rendered)}"


def test_book_menu_follows_the_pdf_book():
    """The site's Book menu lists the chapters of _quarto-pdf.yml in the same order."""
    import yaml

    def config(name):
        return yaml.safe_load((ROOT / "website" / name).read_text(encoding="utf-8"))

    navbar = config("_quarto-web.yml")["website"]["navbar"]["left"]
    menu = next(item["menu"] for item in navbar if item.get("text") == "The Book")
    web = [entry["href"] for entry in menu if "href" in entry]
    parts = [c for c in config("_quarto-pdf.yml")["book"]["chapters"] if isinstance(c, dict)]
    pdf = [page for part in parts for page in part["chapters"]]
    assert [page for page in web if page in pdf] == pdf
