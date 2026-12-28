"""Small graph helpers shared by the search modules."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable


def _adjacency(edges: Iterable[tuple[int, int]]) -> dict[int, set[int]]:
    adj: dict[int, set[int]] = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def connected(n: int, edges: Iterable[tuple[int, int]]) -> bool:
    """True if the graph on nodes 0..n-1 with these edges is connected."""
    adj = _adjacency(edges)
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def two_colouring(n: int, edges: Iterable[tuple[int, int]]) -> dict[int, int] | None:
    """A proper 2-colouring of the component of node 0, or None if it has an odd cycle."""
    adj = _adjacency(edges)
    col, stack = {0: 0}, [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in col:
                col[v] = 1 - col[u]
                stack.append(v)
            elif col[v] == col[u]:
                return None
    return col
