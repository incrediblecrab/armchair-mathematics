```python
from fractions import Fraction
from math import lcm, prod

import networkx as nx
from sympy import Matrix, cancel, symbols


def undecided(reason):
    print("Reason:", reason)
    return "UNDECIDED"


def audit():
    vertices = ("b", "w", "c", "u", "v")
    frozen = ()
    black, white = ("b", "c"), ("w", "u", "v")
    arrows = {("b", "w"), ("c", "u"), ("c", "v")}
    initial = dict(zip(vertices, (2, 1, 1, 1, 2), strict=True))
    n = len(vertices)

    B = Matrix([[int((u, v) in arrows) - int((v, u) in arrows)
                 for v in vertices] for u in vertices])
    partition = set(black).isdisjoint(white) and set(black + white) == set(vertices)
    bipartite = partition and all(
        (u in black and v in white) or (u in white and v in black)
        for u, v in arrows
    )
    quiver_ok = bipartite and B == -B.T and all((v, u) not in arrows for u, v in arrows)
    print("Mutable vertices:", vertices, "rank:", n, "frozen:", frozen)
    print("Exchange matrix:", B.tolist(), "valid bipartite quiver:", quiver_ok)
    if frozen or not quiver_ok:
        return "DOES-NOT-REFUTE"

    gamma, delta = nx.Graph(), nx.Graph()
    for graph in (gamma, delta):
        graph.add_nodes_from(vertices)
    for u, v in arrows:
        (gamma if u in white else delta).add_edge(u, v)
    print("Gamma edges:", list(gamma.edges), "Delta edges:", list(delta.edges))

    if gamma.number_of_edges() != 0:
        return undecided("Gamma is not the claimed union of isolated vertices.")
    h_gamma = 2  # Each A1 reflection negates its coordinate; their product is -I.
    print(f"Gamma = {n}A1, h_Gamma = {h_gamma}")
    print("All arrows go from black sources to white sinks; the half-belts give -B, then B.")

    # Certify a return for ALL real labelings, not just for the given orbit.
    # A subtraction-free rational identity tropicalizes: clearing denominators
    # gives equal positive polynomials, hence equal maximum monomial weights.
    X = dict(zip(vertices, symbols(" ".join(vertices)), strict=True))
    component_periods = []
    for component in nx.connected_components(delta):
        m = len(component)
        if not nx.is_isomorphic(delta.subgraph(component), nx.path_graph(m)):
            return undecided("A Delta component is not a path.")
        p = h_gamma + (m + 1)  # A1 tensor A_m; h(A_m) = m+1.
        y = {v: X[v] for v in component}
        for _ in range(p):
            for side in (black, white):
                y.update({
                    v: cancel((prod(y[j] for j in gamma[v]) +
                               prod(y[j] for j in delta[v])) / y[v])
                    for v in side if v in component
                })
        identity = all(cancel(y[v] - X[v]) == 0 for v in component)
        print(f"{sorted(component)}: A1 tensor A{m}, identity after {p} rounds: {identity}")
        if not identity:
            return undecided("The all-label period certificate failed.")
        component_periods.append(p)

    bound = lcm(*component_periods)
    print("Simultaneous all-label return in tau rounds:", bound)
    print("Initial labels:", initial, "(white at t=0, black at t=1)")

    # On these staggered slices black-first tau moves backward by two in t.
    # Each layer is involutive and its inverse compares the same neighbor sums.
    x = initial.copy()
    red = blue = ties = 0
    f = []
    for period in range(1, bound + 1):
        previous_red = red
        for side in (black, white):
            updates = {}
            for v in side:
                g = sum(x[j] for j in gamma[v])
                d = sum(x[j] for j in delta[v])
                red += (g > d)
                blue += (d > g)
                ties += (g == d)
                updates[v] = max(g, d) - x[v]
            x.update(updates)
        f.append(red - previous_red)
        if x == initial:
            break
    else:
        return undecided("No return within the certified common period.")

    target = h_gamma * n
    print("First return in tau rounds:", period, "admissible time shift:", 2 * period)
    print("Red counts by round:", f, "orbit mean:", Fraction(red, period))
    print("Red:", red, "blue:", blue, "ties:", ties, "generic:", ties == 0)
    print("Conjectured red count h_Gamma * n:", target)
    return "REFUTES" if ties == 0 and red != target else "DOES-NOT-REFUTE"


if __name__ == "__main__":
    print("VERDICT:", audit())
```
