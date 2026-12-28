"""Formatting helpers for the Quarto pages: links, numbers and the API dictionary.

Nothing here is mathematics, so it is not part of the ``mixed_sign_coxeter`` package.
Pages in ``website/`` can ``import _site_helpers`` directly, because Quarto runs them in
this folder.
"""

from __future__ import annotations

import inspect
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "maintenance"))

from sync_theorem_registry import _LEAN_DECL, REPO_BLOB, find_decl, lean_files  # noqa: E402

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
