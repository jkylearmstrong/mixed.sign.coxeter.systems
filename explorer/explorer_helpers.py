"""Pure helpers for the Shiny explorer (no Shiny or plotting imports, so they are tested in CI)."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path
from typing import Any

import sympy as sp

ROOT = Path(__file__).resolve().parent.parent
THEOREMS_PATH = ROOT / "data" / "theorems.yml"


def parse_weight_str(raw: str) -> Any:
    """An edge weight from text: ``oo``/``inf``/``∞``, or a number >= 2.

    Raises ValueError for anything else (it used to fall back to 3 silently).
    """
    s = raw.strip().lower()
    if s in ("oo", "inf", "∞"):
        return sp.oo
    try:
        r = sp.Rational(s)
    except (TypeError, ValueError, SyntaxError):
        r = None
    if r is not None:
        if r >= 2:
            return int(r) if r.is_Integer else r
        raise ValueError(f"edge weight must be >= 2 or oo, got {raw!r}")
    try:
        f = float(s)
    except ValueError:
        raise ValueError(f"not an edge weight: {raw!r}") from None
    if f >= 2.0:
        return sp.Float(f)
    raise ValueError(f"edge weight must be >= 2 or oo, got {raw!r}")


def parse_edges_param(raw: str, n: int) -> tuple[list[tuple[int, int, Any]], list[str]]:
    """Edges from a share-link parameter like ``0-1,1-2:4,2-3:oo``.

    Returns (edges, problems). A malformed item is skipped and reported instead of
    raising, so a bad link still opens the explorer.
    """
    edges: list[tuple[int, int, Any]] = []
    problems: list[str] = []
    for item in raw.split(","):
        item = item.strip()
        if not item:
            continue
        pair_s, _, w_s = item.partition(":")
        try:
            w = parse_weight_str(w_s) if w_s else 3
            u_s, sep, v_s = pair_s.partition("-")
            if not sep:
                raise ValueError(f"expected u-v, got {pair_s!r}")
            u, v = int(u_s), int(v_s)
        except ValueError as exc:
            problems.append(f"{item}: {exc}")
            continue
        if not (0 <= u < n and 0 <= v < n) or u == v:
            problems.append(f"{item}: nodes must be distinct and in 0..{n - 1}")
            continue
        edges.append((min(u, v), max(u, v), w))
    return edges, problems


def principal_spectrum(g, order: Sequence[int]) -> list[complex]:
    """Eigenvalues of the principal element, from high-precision roots of its exact
    characteristic polynomial: the same values ``spectral_radius`` uses."""
    return list(g._eigenvalues_high_prec(tuple(order)))


def load_theorems() -> list[dict[str, Any]]:
    """Entries of the traceability registry ``data/theorems.yml``."""
    import yaml

    if not THEOREMS_PATH.exists():
        return []
    data = yaml.safe_load(THEOREMS_PATH.read_text(encoding="utf-8")) or {}
    return list(data.get("theorems", []))


def registry_entries_for_preset(preset: str) -> list[dict[str, Any]]:
    """Registry results whose example graph is this explorer preset."""
    return [t for t in load_theorems() if t.get("preset") == preset]
