```python
from collections import Counter
from functools import cache
from itertools import combinations

import networkx as nx


def build_h(d):
    g = nx.Graph()
    for i in range(3):
        g.add_edges_from(combinations(((i, j) for j in range(d)), 2))
    for i in range(3):
        for j in range(d // 2):
            g.add_edge((i, d // 2 + j), ((i + 1) % 3, j))
    return g


def base_complement(n, r):
    # Two equal parts and one extra vertex. Delete a diagonal matching
    # and a shifted matching, then attach the extra vertex.
    side, half = n // 2, r // 2
    j = nx.Graph()
    j.add_nodes_from(range(n))
    for x in range(side):
        for y in range(side):
            if x != y and not (x < half and y == (x + 1) % half):
                j.add_edge(x, side + y)
    for x in range(half):
        j.add_edge(n - 1, x)
        j.add_edge(n - 1, side + x)
    return j


def audit(name, g, expected_n, expected_d):
    simple = not g.is_directed() and not g.is_multigraph() and not nx.number_of_selfloops(g)
    degrees = dict(Counter(d for _, d in g.degree()))
    tau = nu = 0
    for x, y, z in combinations(g, 3):
        edges = (y in g[x]) + (z in g[x]) + (z in g[y])
        tau += edges == 3
        nu += edges == 2  # Each such vertex set induces exactly one P3.
    m = g.number_of_edges()
    print(f"{name}: simple={simple}, n={len(g)}, m={m}, "
          f"degree histogram={degrees}, tau={tau}, nu={nu}")
    ok = (simple and len(g) == expected_n and degrees == {expected_d: expected_n}
          and 2 * m == expected_n * expected_d)
    return ok, tau, nu


@cache
def square_sum_upper(m, cap):
    """Upper bound on the sum of squared degrees with m edges and maximum degree <= cap."""
    if m == 0:
        return 0
    bounds = []
    for h in range(1, min(m, cap) + 1):  # Actual maximum degree
        rest = m - h
        # Delete a vertex of degree h. Restoring it adds h^2 + h plus
        # twice the sum of its neighbors' degrees in the remaining graph.
        # That neighbor sum is at most the entire remaining degree sum.
        deletion = square_sum_upper(rest, h) + h * h + h + 4 * rest
        bounds.append(min(2 * m * h, deletion))
    return max(bounds)


def certify_triangle_minimum(n, r, target):
    # Suppose an r-regular graph J has fewer than target triangles.
    # Some vertex v is in at most k triangles; N(v) thus spans at most k edges.
    # In any cut (A,B), 2(e(B)-e(A)) = r(|B|-|A|) by degree sums.
    k = 3 * (target - 1) // n
    uncut = 2 * k + r * (n - 2 * r) // 2  # Cut with A=N(v)
    print(f"If tau(J) <= {target - 1}, some vertex is in <= {k} triangles "
          f"and a maximum cut leaves <= {uncut} internal edges.")

    # At a maximum cut, moving a single vertex cannot improve the cut,
    # so each internal degree is at most floor(r/2).
    def mixed_triangle_lower(size, m):
        # For internal edge xy, at least 2r - (n-size) - d_in(x) - d_in(y)
        # vertices across the cut neighbor both ends. Summing counts each
        # triangle with its unique internal edge in this part exactly once
        # when using actual common-neighbor counts.
        return max(0, m * (2 * r - (n - size)) - square_sum_upper(m, r // 2))

    lower_bounds = []
    for a in range(n // 2 + 1):
        b = n - a
        gap, remainder = divmod(r * (b - a), 2)
        if remainder or gap > uncut:
            continue
        max_ea = (uncut - gap) // 2
        lower = min(mixed_triangle_lower(a, ea) + mixed_triangle_lower(b, ea + gap)
                    for ea in range(max_ea + 1))
        print(f"  cut sizes {a},{b}: e(A)=0..{max_ea}, e(B)=e(A)+{gap}, "
              f"implying tau(J) >= {lower}")
        lower_bounds.append(lower)
    return all(lower >= target for lower in lower_bounds)


def undecided(reason):
    print("Reason:", reason)
    print("VERDICT: UNDECIDED")


def main():
    d, n, p = 28, 55, 1
    r = n - 1 - d
    print(f"d={d}, n={n}, p={p}, complement degree={r}")
    if not isinstance(p, int) or p <= 0:
        return undecided("The expansion parameter is not a positive integer.")

    h = build_h(d)
    j = base_complement(n, r)
    f = nx.complement(j)
    fp = nx.disjoint_union_all([f] + [nx.complete_graph(d + 1) for _ in range(p)])
    big_n = n + p * (d + 1)

    ok_j, tau_j, _ = audit("J = complement of base candidate", j, n, r)
    ok_f, _, nu_f = audit("base candidate G0", f, n, d)
    ok_fp, _, nu_fp = audit("G0(p)", fp, big_n, d)
    ok_h, _, nu_h = audit("H", h, big_n, d)
    if not all((ok_j, ok_f, ok_fp, ok_h)):
        return undecided("A graph failed its simplicity, size, edge-count, or degree check.")

    print("At both sizes the average degree is the integer d, so almost-regular "
          "graphs with these edge counts are necessarily d-regular.")
    if not certify_triangle_minimum(n, r, tau_j):
        return undecided("The cut bounds do not certify base optimality.")

    # An induced P3 in F corresponds to a triple with just one edge xy in
    # its complement J. The third vertex lies outside N(x) union N(y).
    # Summing n-2r+|N(x) intersect N(y)| over xy counts every such triple.
    minimum = (n * r // 2) * (n - 2 * r) + 3 * tau_j
    if nu_f != minimum or nu_fp != nu_f:
        return undecided("Direct counts disagree with the complement or disjoint-union identity.")

    print(f"Certified minimum complement tau={tau_j}; minimum base nu={minimum}, "
          "attained by G0.")
    print(f"Every F union K_{d + 1} has nu=nu(F) >= {minimum}: "
          "an induced P3 is connected and cannot lie in a clique.")
    if nu_h < minimum:
        print(f"H belongs to R(G0(p)) and has nu={nu_h} < {minimum}. "
              "Thus G0 is nu-min but G0(p) is not. Moreover, no minimizer in "
              "the finite nonempty enlarged class can be one of the proposed unions.")
        print("VERDICT: REFUTES")
    else:
        print("H does not improve on the certified optimal-base union.")
        print("VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
