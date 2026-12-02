```python
def is_regular_simple(g, order, degree):
    return len(g) == order and all(
        len(row) == degree
        and u not in row
        and all(0 <= v < order and u in g[v] for v in row)
        for u, row in enumerate(g)
    )


def construct():
    A, B, C = (range(start, start + 48) for start in (0, 48, 96))
    g = [{v for v in range(144) if u // 48 != v // 48} for u in range(144)]
    omissions = []
    for i in range(24):
        omissions.extend(((A[i], B[i]), (B[24 + i], C[i]), (C[24 + i], A[24 + i])))
    for u, v in omissions:
        g[u].remove(v)
        g[v].remove(u)
    endpoints = sorted(v for edge in omissions for v in edge)
    return g, len(omissions), endpoints == list(range(len(g)))


def triangle_bounds(s, d):
    # Let T be the triangle count of ANY simple d-regular graph on s vertices.
    # The cut separating N(v) from its complement has d^2 - 2*e(N(v))
    # crossing edges. Each edge in N(v) forms a triangle with v, so a
    # maximum cut has at least d^2 - 2*T crossing edges.
    small = s // 2
    slack = small * (s - small) - d * d

    # In a maximum cut let r be the largest within-side degree. Moving
    # one vertex cannot improve the cut, so r <= d//2.
    bounds = []
    for r in range(d // 2 + 1):
        # A vertex attaining r has r*(d-r) pairs of neighbors across the
        # cut. Each pair forms a triangle or is a missing crossing edge.
        # There are at most slack + 2*T missing crossing edges in total.
        via_vertex = (r * (d - r) - slack + 2) // 3  # ceil((r*(d-r)-slack)/3)

        # For cut sides X,Y with |Y| >= |X|, subtracting degree sums gives
        # 2*(e(Y)-e(X)) = d*(|Y|-|X|). Each edge in Y has at least
        # 2*(d-r)-|X| common neighbors in X. These triangles have a
        # unique edge in Y, so there is no double counting.
        edges_in_y = d * (s % 2) // 2  # lower bound
        via_edges = edges_in_y * max(0, 2 * (d - r) - small)
        bounds.append(max(via_vertex, via_edges))
    return bounds


def main():
    n, k = 72, 23
    order, degree = 2 * n, n + k
    p, s, d = n - k, n + k, 2 * k
    g, omissions, matching = construct()
    k_ok = 2 <= k <= n - 1
    outer_ok = is_regular_simple(g, order, degree)
    print(f"n={n}, k={k}, k in required range: {k_ok}")
    print(f"Omissions={omissions}, perfect matching: {matching}")
    print(f"Construction: vertices={len(g)}, degrees={sorted(set(map(len, g)))}")
    print(f"Construction witnesses nonemptiness of R_{degree}({order}): {outer_ok}")

    # This circulant witnesses only nonemptiness, not trace-minimality.
    # A finite nonempty class has a least sequence under the quoted order.
    h = [{(u + j) % s for j in range(-k, k + 1) if j} for u in range(s)]
    inner_ok = is_regular_simple(h, s, d)
    print(f"Circulant witness in R_{d}({s}): {inner_ok}")
    # Joining disjoint simple graphs preserves simplicity. The independent
    # side sees all s inner vertices; each inner vertex gains p neighbors.
    join_ok = p >= 0 and p + s == order and s == degree and d + p == degree
    print(f"Join: order={p+s}, side degrees=({s}, {d+p}), required parameters: {join_ok}")

    if not matching or not inner_ok or not join_ok:
        print("Construction or join prerequisites could not be certified.")
        print("VERDICT: UNDECIDED")
        return
    if not k_ok or not outer_ok:
        print("VERDICT: DOES-NOT-REFUTE")
        return

    # For a simple undirected graph, (A^2)[u,v] counts common neighbors.
    a1 = sum(u in row for u, row in enumerate(g))
    a2 = sum(map(len, g))
    a3 = sum(len(row & g[v]) for row in g for v in row)
    prefix = (a1, a2, a3)
    print(f"Construction: edges={a2//2}, triangles={a3//6}, traces 1..3={prefix}")

    bounds = triangle_bounds(s, d)
    inner_lb = min(bounds)  # the actual maximum cut realizes some r in the list
    print("Inner triangle lower bounds by maximum within-side degree r=0,1,...:", bounds)
    print(f"Triangle lower bound for every inner graph, hence for every S: {inner_lb}")

    # Every join triangle is internal to S or uses one independent vertex
    # and one edge of S. Each triangle contributes six closed 3-walks.
    inner_edges = s * d // 2
    join_tri_lb = p * inner_edges + inner_lb
    join_prefix_lb = (0, order * degree, 6 * join_tri_lb)
    print(f"Inner edges={inner_edges}, join triangles >= {join_tri_lb}")
    print(f"Join traces: a1={join_prefix_lb[0]}, a2={join_prefix_lb[1]}, a3>={join_prefix_lb[2]}")

    if prefix < join_prefix_lb:
        print("VERDICT: REFUTES")
    else:
        print("The certified trace prefix does not settle the comparison.")
        print("VERDICT: UNDECIDED")


if __name__ == "__main__":
    main()
```
