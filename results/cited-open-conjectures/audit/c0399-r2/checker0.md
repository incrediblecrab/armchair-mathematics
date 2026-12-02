```python
from collections import Counter
from fractions import Fraction
from math import lcm

import networkx as nx


def path_factors(component):
    """Recognize a product of two paths, preserving the two edge directions."""
    for a in range(1, len(component) + 1):
        b, remainder = divmod(len(component), a)
        if remainder:
            continue
        grid = nx.grid_2d_graph(a, b)
        for u, v in grid.edges:
            grid.edges[u, v]["axis"] = "G" if u[0] != v[0] else "D"
        if nx.is_isomorphic(component, grid,
                             edge_match=lambda x, y: x["axis"] == y["axis"]):
            return a, b
    return None


def mutate_matrix(B, indices):
    for k in indices:
        B = tuple(tuple(
            -x if i == k or j == k else
            x + max(B[i][k], 0) * max(B[k][j], 0)
              - max(-B[i][k], 0) * max(-B[k][j], 0)
            for j, x in enumerate(row)) for i, row in enumerate(B))
    return B


def sweep(state, parts, neighbors):
    state = state.copy()
    colors = {}
    for part in parts:
        updates = {}
        for v in part:
            g, d = (sum(state[u] for u in side) for side in neighbors[v])
            colors[v] = "red" if g > d else "blue" if d > g else "tie"
            updates[v] = max(g, d) - state[v]
        state.update(updates)
    return state, colors


def counts(steps, vertices):
    c = Counter(step[v] for step in steps for v in vertices)
    return c["red"], c["blue"], c["tie"]


def main():
    black, white = ("b", "p", "q"), ("w", "u", "v")
    vertices, frozen = black + white, ()
    initial = {"b": 1, "w": 3, "p": 1, "q": 2, "u": 3, "v": 5}
    gamma = (("w", "b"), ("u", "p"), ("v", "q"))
    delta = (("p", "v"), ("q", "u"))
    n = len(vertices)

    graph = nx.Graph()
    graph.add_nodes_from(vertices)
    graph.add_edges_from(gamma, axis="G")
    graph.add_edges_from(delta, axis="D")
    seed_ok = (
        len(set(vertices)) == n and set(vertices) == set(initial)
        and not frozen and graph.number_of_edges() == len(gamma + delta)
        and all(i in white and j in black for i, j in gamma)
        and all(i in black and j in white for i, j in delta)
    )
    print(f"Mutable rank={n}; frozen={len(frozen)}; bipartite directed seed valid={seed_ok}")
    print("White at t=0:", {v: initial[v] for v in white},
          "black at t=1:", {v: initial[v] for v in black})
    if not seed_ok:
        print("VERDICT: UNDECIDED (invalid construction data)")
        return

    arrows = set(gamma + delta)
    B = tuple(tuple(int((u, v) in arrows) - int((v, u) in arrows)
                    for v in vertices) for u in vertices)
    half = mutate_matrix(B, map(vertices.index, black))
    reversed_B = tuple(tuple(-x for x in row) for row in B)
    recurrent = half == reversed_B and mutate_matrix(half, map(vertices.index, white)) == B
    print("Exchange matrices on the belt are B, -B, B:", recurrent)
    if not recurrent:
        print("VERDICT: UNDECIDED (fixed-direction belt not certified)")
        return

    blocks = []
    for component in sorted(nx.connected_components(graph), key=min):
        factors = path_factors(graph.subgraph(component))
        if factors is None:
            print("VERDICT: UNDECIDED (Dynkin product certificate not found)")
            return
        a, b = factors
        hg, hd = a + 1, b + 1  # Coxeter number of A_r is r+1.
        blocks.append((tuple(sorted(component)), hg, hd))
        print(f"{sorted(component)}: A{a} x A{b}, h_Gamma={hg}, h_Delta={hd}, "
              f"Theorem 1.1 period={hg + hd} sweeps")

    # The quoted conjecture requires periodicity, not connectedness.
    # The product theorem applies separately on each independent component.
    bound = lcm(*(hg + hd for _, hg, hd in blocks))
    print(f"All-label period certificate: {bound} sweeps, time shift {2 * bound}")
    gamma_numbers = {hg for _, hg, _ in blocks}
    if len(gamma_numbers) != 1:
        print("VERDICT: UNDECIDED (no common Gamma Coxeter number certified)")
        return
    h_gamma, = gamma_numbers

    neighbors = {
        v: tuple(tuple(u for u, data in graph[v].items() if data["axis"] == axis)
                 for axis in ("G", "D"))
        for v in vertices
    }
    # With the quoted initial parity, black first computes black at -1
    # from white at 0. Each full sweep thus shifts the slice by -2.
    states, steps = [initial], []
    for _ in range(bound):
        state, colors = sweep(states[-1], (black, white), neighbors)
        states.append(state)
        steps.append(colors)
        if state == initial:
            break

    period = len(steps)
    if states[-1] != initial or bound % period:
        print("VERDICT: UNDECIDED (orbit inconsistent with period certificate)")
        return

    for component, hg, _ in blocks:
        p = next(i for i in range(1, period + 1)
                 if all(states[i][v] == initial[v] for v in component))
        print(f"{component}: first return={p} sweeps, "
              f"(red, blue, ties)={counts(steps[:p], component)}, "
              f"component prediction={hg * len(component)}")

    red, blue, ties = counts(steps, vertices)
    target = h_gamma * n
    print(f"Whole labeled orbit: first return={period} sweeps, 2N={2 * period}, "
          f"red={red}, blue={blue}, ties={ties}, generic={ties == 0}")
    print(f"Mean red per sweep={Fraction(red, period)}; h_Gamma*n={h_gamma}*{n}={target}")
    print("VERDICT: REFUTES" if ties == 0 and red != target else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
