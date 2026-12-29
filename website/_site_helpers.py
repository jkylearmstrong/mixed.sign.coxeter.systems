"""Formatting helpers for the Quarto pages: links, numbers and the API dictionary.

Nothing here is mathematics, so it is not part of the ``mixed_sign_coxeter`` package.
Pages in ``website/`` can ``import _site_helpers`` directly, because Quarto runs them in
this folder.
"""

from __future__ import annotations

import csv
import html
import inspect
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "maintenance"))

from sync_theorem_registry import (  # noqa: E402
    _LEAN_DECL,
    _PY_DECL,
    REPO_BLOB,
    _find_lean,
    find_decl,
    lean_files,
    python_files,
)

_BR = r"\{(?:[^{}]|\{[^{}]*\})*\}"
_BARE_TEX = re.compile(
    rf"\\(?:frac{_BR}{_BR}|"
    rf"(?:mathbb|mathcal|mathrm|widetilde|hat|sqrt){_BR}|"
    r"[A-Za-z]+|[{}])"
)


def lean_link(name: str) -> str:
    """Markdown link to a Lean declaration, with its current line number."""
    location = find_decl(name, lean_files(), _LEAN_DECL)
    if location is None:
        raise LookupError(f"Lean declaration {name!r} not found.")
    return f"[`{name}`]({location.url()})"


def format_number(x, digits: int = 3) -> str:
    """``x`` to at most ``digits`` decimals, without trailing zeros."""
    return f"{float(x):.{digits}f}".rstrip("0").rstrip(".")


def format_statement(statement: str) -> str:
    """Prepare a dissertation statement for a Markdown table.

    Wraps bare LaTeX macros (and their brace arguments) in $...$ so that Pandoc and
    LuaLaTeX set them in math mode, and escapes pipes.
    """
    return _BARE_TEX.sub(lambda m: f"${m.group(0)}$", statement).replace("|", r"\|")


# ---------------------------------------------------------------- reference.qmd


def source_link(obj) -> str:
    """Markdown link to the source line of a package function or class ('' if unknown)."""
    try:
        path = Path(inspect.getsourcefile(obj)).resolve()
        _, line = inspect.getsourcelines(obj)
        return f"[source]({REPO_BLOB}{path.relative_to(ROOT).as_posix()}#L{line})"
    except (OSError, TypeError, ValueError):
        return ""


def first_line(obj) -> str:
    """First line of the docstring, safe inside a Markdown table."""
    doc = inspect.getdoc(obj) or ""
    return doc.splitlines()[0].strip().replace("|", r"\|") if doc else "—"


def slug(name: str) -> str:
    """Anchor of a symbol's entry in the API dictionary."""
    return f"api-{name.lower().replace('_', '-')}"


def kind(obj) -> str:
    return "class" if inspect.isclass(obj) else "function"


def _signature(obj, fallback: str) -> str:
    try:
        return str(inspect.signature(obj))
    except (TypeError, ValueError):
        return fallback


def _public_members(cls) -> list[tuple[str, object]]:
    """Public methods and properties defined in the package (not inherited from elsewhere)."""
    members = []
    for name, member in inspect.getmembers(cls):
        is_property = isinstance(member, property)
        if name.startswith("_") or not (is_property or inspect.isroutine(member)):
            continue
        owner = getattr(member.fget if is_property else member, "__module__", None) or ""
        if owner.startswith("mixed_sign_coxeter"):
            members.append((name, member))
    return members


def render_symbol(module_name: str, name: str, obj) -> None:
    """Print the API dictionary entry of one symbol as Markdown."""
    source = source_link(obj)
    print(f"### `{name}` {{#{slug(name)}}}\n")
    print(f"*{kind(obj)} in `{module_name}`*{f' · {source}' if source else ''}\n")
    print(f"```python\n{name}{_signature(obj, '()')}\n```\n")
    doc = inspect.getdoc(obj)
    if doc:
        print(f"{doc}\n")
    members = _public_members(obj) if inspect.isclass(obj) else []
    if members:
        print("**Methods & Properties**\n")
        print("| Member | Signature / Type | Summary |")
        print("| :--- | :--- | :--- |")
        for mname, member in members:
            sig = "@property" if isinstance(member, property) else \
                f"`{mname}{_signature(member, '(...)')}`"
            print(f"| `{mname}` | {sig} | {first_line(member)} |")
        print()


# ---------------------------------------------------------------- fidelity.qmd

FIDELITY_VERDICTS = {
    "same": ("Same", "bg-success"),
    "stronger": ("Stronger", "bg-primary"),
    "corrected": ("Corrected", "bg-warning text-dark"),
    "weaker": ("Weaker", "bg-danger"),
    "python": ("Python only", "bg-info text-dark"),
    "question": ("Question", "bg-light text-dark border"),
    "prose": ("Prose", "bg-secondary"),
}


def load_fidelity() -> dict:
    """``data/fidelity.yml``, the comparison of each printed statement with its Lean text."""
    return yaml.safe_load((ROOT / "data" / "fidelity.yml").read_text(encoding="utf-8"))


def load_statements() -> list[dict[str, str]]:
    """The rows of the 107-statement index, in the order of the dissertation."""
    path = ROOT / "original" / "mixed_sign_coxeter_statements_lean.csv"
    with path.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def headline_statements() -> dict[str, str]:
    """The Lean statements in ``lean/Headline.lean``, by theorem name, without docstrings."""
    text = (ROOT / "lean" / "Headline.lean").read_text(encoding="utf-8")
    return {m[1]: m[0] for m in
            re.finditer(r"(?ms)^theorem (\w+).*?(?= := by\n  sorry$)", text)}


def headline_printed() -> dict[str, str]:
    """The printed text of the headline theorems with its formulas marked (``data/headline.yml``)."""
    return yaml.safe_load((ROOT / "data" / "headline.yml").read_text(encoding="utf-8"))


def headline_number(name: str) -> str:
    """``3.18`` for ``corollary_3_18``."""
    return ".".join(name.split("_")[1:])


def verdict_badge(verdict: str) -> str:
    text, css = FIDELITY_VERDICTS[verdict]
    return f'<span class="badge {css}">{text}</span>'


def _locate_lean(name: str, files: str = ""):
    """Find a declaration, looking first in the modules listed in ``files``."""
    prefer = [f"lean/MixedSignCoxeter/{part.strip().rsplit('/', 1)[-1]}"
              for part in files.split(";") if part.strip()]
    location = _find_lean(name, lean_files(), prefer)
    if location is None:
        raise LookupError(f"Lean declaration {name!r} not found.")
    return location


def lean_anchor(name: str, files: str = "") -> str:
    """HTML link to a Lean declaration, which may be given with its namespace."""
    return f'<a href="{_locate_lean(name, files).url()}"><code>{html.escape(name)}</code></a>'


def lean_source(name: str, files: str = "") -> str:
    """Source text of a Lean definition, without its docstring."""
    location = _locate_lean(name, files)
    lines = location.path.read_text(encoding="utf-8").splitlines()[location.line - 1:]
    end = next((i for i, line in enumerate(lines) if not line.strip()), len(lines))
    return "\n".join(lines[:end])


def python_anchor(name: str) -> str:
    """HTML link to a function or method of the package."""
    location = find_decl(name.split(".")[-1], python_files(), _PY_DECL)
    if location is None:
        raise LookupError(f"Python definition {name!r} not found.")
    return f'<a href="{location.url()}"><code>{html.escape(name)}</code></a>'


def fidelity_lean_cell(row: dict[str, str], shown: int = 3) -> str:
    """Links to the Lean declarations of a statement; the ones after ``shown`` are folded."""
    links = [lean_anchor(s.strip(), row["lean_file"]) for s in row["lean_symbol"].split(";") if s.strip()]
    if not links:
        return "—"
    cell = "<br>".join(links[:shown])
    if len(links) > shown:
        rest = "<br>".join(links[shown:])
        cell += f"<details><summary>{len(links) - shown} more</summary>{rest}</details>"
    return cell


def fidelity_note_cell(entry: dict) -> str:
    """The notes of one entry of ``data/fidelity.yml`` as HTML."""
    parts = [html.escape(entry["note"])] if entry.get("note") else []
    if entry.get("missing"):
        parts.append(f"<em>Not in Lean:</em> {html.escape(entry['missing'])}")
    if entry.get("python"):
        parts.append(f"<em>Python:</em> {python_anchor(entry['python'])}")
    return "<br>".join(parts)
