"""Pictures of signed graphs and of rank-2 roots (needs matplotlib).

Install with ``pip install "mixed-sign-coxeter[plot]"``. The package itself does not import this
module, so everything else works without matplotlib.
"""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np
import sympy as sp

from .cosine_graph import CosineCoxeterGraph
from .group import generate_roots, root_sign
from .mixed_sign import MixedSignCoxeterGraph
from .numeric import circle_positions
from .reflection_system import ReflectionSystem

try:
    import matplotlib.pyplot as plt
    from matplotlib.axes import Axes
    from matplotlib.figure import Figure
    from matplotlib.lines import Line2D
except ImportError as exc:  # pragma: no cover - depends on the environment
    raise ImportError(
        'mixed_sign_coxeter.plotting needs matplotlib: pip install "mixed-sign-coxeter[plot]"'
    ) from exc

PLUS_COLOR = "#1f77b4"
MINUS_COLOR = "#d62728"
ROOT_COLORS = {"positive": "C2", "negative": "C3", "neither": "C4"}


def _edge_labels(g: MixedSignCoxeterGraph | CosineCoxeterGraph) -> dict[tuple[int, int], str]:
    """Edges with the text to print on them ('' for the default label 3)."""
    if isinstance(g, CosineCoxeterGraph):
        return {edge: f"{float(c):.3g}" for edge, c in g.cosines.items()}
    return {
        edge: "" if m == 3 else "∞" if m == sp.oo else f"{m:.4g}" if isinstance(m, sp.Float) else str(m)
        for edge, m in g.edges.items()
    }


def draw_signed_graph(
    g: MixedSignCoxeterGraph | CosineCoxeterGraph,
    coords: Sequence[tuple[float, float]] | None = None,
    labels: Sequence[str] | None = None,
    title: str = "",
    ax: Axes | None = None,
) -> Axes:
    """Draw a signed graph with '+' nodes blue and '-' nodes red, and return the axes.

    Edges carry their label m, except that m = 3 is left off as usual; for a
    ``CosineCoxeterGraph`` they carry their cosine. ``coords`` defaults to a line for a
    path numbered in order and to a circle otherwise. ``labels`` defaults to the node
    number, counted from 1 as in the dissertation, with its sign.
    """
    edges = _edge_labels(g)
    if coords is None:
        if g.n <= 2 or all(abs(u - v) == 1 for u, v in edges):
            coords = [(i * 1.2, 0.0) for i in range(g.n)]
        else:
            coords = list(circle_positions(g.n).values())
    if ax is None:
        _, ax = plt.subplots(figsize=(4.5, 3.2))
    xy = np.asarray(coords, dtype=float)

    for (i, j), text in edges.items():
        (x0, y0), (x1, y1) = xy[i], xy[j]
        ax.plot([x0, x1], [y0, y1], color="#333333", lw=2.0, zorder=1)
        if text:
            ax.text((x0 + x1) / 2, (y0 + y1) / 2 + 0.08, text, ha="center", va="bottom",
                    fontsize=10, fontweight="bold",
                    bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.85))

    for i, sign in enumerate(g.signs):
        x, y = xy[i]
        ax.scatter([x], [y], s=520, c=PLUS_COLOR if sign == 1 else MINUS_COLOR,
                   edgecolors="black", linewidths=1.5, zorder=3)
        ax.text(x, y, labels[i] if labels else f"{i + 1}({'+' if sign == 1 else '-'})",
                ha="center", va="center", color="white", fontsize=10.5, fontweight="bold",
                zorder=4)

    ax.set_title(title, fontsize=12, pad=8)
    ax.set_aspect("equal")
    pad = 0.45
    ax.set_xlim(xy[:, 0].min() - pad, xy[:, 0].max() + pad)
    ax.set_ylim(xy[:, 1].min() - pad, xy[:, 1].max() + pad)
    ax.axis("off")
    return ax


def draw_roots(
    system: ReflectionSystem, max_word_length: int = 7, size: float = 7, title: str = "",
    ax: Axes | None = None,
) -> Axes:
    """Draw the roots of a rank-2 system on their level curves, and return the axes.

    The axes are the coefficients of e_0 and e_1. Every reflection preserves
    Q(v) = B(v, v), so the root w(e_i) lies on the curve Q = B(e_i, e_i): an ellipse,
    a pair of parallel lines or a hyperbola, according to the signature. Curves with
    Q > 0 are solid and those with Q < 0 dashed. Roots are coloured by ``root_sign``
    (add ``root_legend``), and those with a coordinate larger than ``size`` are left out.
    """
    if system.n != 2:
        raise ValueError(f"draw_roots needs a rank-2 system, got rank {system.n}.")
    if ax is None:
        _, ax = plt.subplots(figsize=(4.5, 4.5))
    B = system.B_numpy()
    X, Y = np.meshgrid(np.linspace(-size, size, 600), np.linspace(-size, size, 600))
    Q = B[0, 0] * X**2 + 2 * B[0, 1] * X * Y + B[1, 1] * Y**2
    for level in sorted({B[0, 0], B[1, 1]}):
        ax.contour(X, Y, Q, levels=[level], colors="C0" if level > 0 else "C1",
                   linewidths=1.2, linestyles="-" if level > 0 else "--")
    for root in generate_roots(system, max_word_length)[0]:
        x, y = (float(c) for c in root)
        if max(abs(x), abs(y)) <= size:
            ax.plot(x, y, "o", color=ROOT_COLORS[root_sign(root)], ms=6)
    ax.axhline(0, color="grey", lw=0.5)
    ax.axvline(0, color="grey", lw=0.5)
    ax.set_title(title)
    ax.set_xlabel("coefficient of e₀")
    ax.set_ylabel("coefficient of e₁")
    ax.set_aspect("equal")
    ax.set_xlim(-size, size)
    ax.set_ylim(-size, size)
    return ax


def root_legend(fig: Figure) -> None:
    """Add the positive / negative / neither key for ``draw_roots`` below a figure."""
    fig.legend(
        handles=[Line2D([], [], marker="o", ls="", color=color, label=name)
                 for name, color in ROOT_COLORS.items()],
        loc="lower center", ncol=3, frameon=False)
    fig.tight_layout(rect=(0, 0.06, 1, 1))
