```python
from bisect import bisect_right
from math import gcd, isqrt, prod
from time import monotonic

def compatibility_graph(N):
    m, cap = N // 2, N**3
    B = [1]
    steps = [(1, 1)]
    for j in range(1, m + 1):
        a, b = N - j + 1, j
        B.append(B[-1] * a // b)
        g = gcd(a, b)
        steps.append((a // g, b // g))

    graph = [{} for _ in B]
    for i, Bi in enumerate(B):
        # Only the raw ratio is monotone. A failed edge never ends this loop.
        stop = bisect_right(B, Bi * cap, i + 1)
        p = q = 1
        for j in range(i + 1, stop):
            a, b = steps[j]
            g, h = gcd(p, b), gcd(q, a)
            p, q = (p // g) * (a // h), (q // h) * (b // g)
            if p <= cap and q <= cap:
                graph[i][j] = (p, q)
    return B, graph

def certificate(N, sites, kind):
    n = N + (kind == "jumps")
    if kind == "support":
        F = [int(x in sites) for x in range(n + 1)]
    else:
        F = [0]
        for x in range(n):
            F.append(F[-1] ^ int(x in sites))
    if min(F) == max(F):
        return None
    order = n - 3
    diffs = [0] * 4
    weight = (-1)**order
    for j in range(order + 1):
        for start in range(4):
            diffs[start] += weight * F[start + j]
        weight = -weight * (order - j) // (j + 1)
    assert diffs == [0, 0, 0, 0], (n, sites, kind, diffs)
    return n, kind, sites, tuple(diffs)

def scan(N):
    B, graph = compatibility_graph(N)
    triangles = feasible_sums = root_pairs = equal_products = 0
    hits = []
    for i, edges in enumerate(graph):
        for j, (pj, qj) in edges.items():
            for k in edges.keys() & graph[j].keys():
                triangles += 1
                pk, qk = edges[k]
                a, b, c = j - i, k - j, k - i

                # At X=k+t the Lagrange interpolant, up to positive scale, is
                # U*t*(t+b) + V*t*(t+c) + W*(t+b)*(t+c).
                U = b*b * pj*pk
                V = -c*c * qj*pk
                W = a*a * qk*pj
                A = U + V + W
                if A <= 0:
                    continue
                S, rem = divmod(-(U*b + V*c + W*(b+c)), A)
                if rem or not 3 <= S < 2*(N-k):
                    continue
                feasible_sums += 1
                P, rem = divmod(W*b*c, A)
                if rem or S*S <= 4*P:
                    continue
                d = isqrt(S*S - 4*P)
                if d*d != S*S - 4*P or (S-d) % 2:
                    continue
                x, y = k + (S-d)//2, k + (S+d)//2
                if not k < x < y <= N:
                    continue
                root_pairs += 1
                sites = (i, j, k, x, y)
                products = {
                    B[min(z, N-z)] * prod(abs(z-h) for h in sites if h != z)
                    for z in sites
                }
                if len(products) != 1:
                    continue
                equal_products += 1
                gaps = [v-u for u, v in zip(sites, sites[1:])]
                for kind, allowed in (
                    ("support", all(g % 2 for g in gaps)),
                    ("jumps", all(g % 2 == 0 for g in gaps)),
                ):
                    if allowed:
                        cert = certificate(N, sites, kind)
                        if cert is not None:
                            hits.append(cert)
    return (sum(map(len, graph)), triangles, feasible_sums, root_pairs,
            equal_products, len(hits)), hits

# Positive control: recover {0,1,2,3,4}, then reject its constant profile.
control, control_hits = scan(4)
assert control[1:] == (1, 1, 1, 1, 0) and not control_hits

lo, hi = 8192, 8256
totals = [0] * 6
row_triangles = []
start = monotonic()
print("Counts: edges, triangles, feasible integer root sums, in-grid integer root pairs, equal products, certificates")
for N in range(lo, hi + 1):
    counts, hits = scan(N)
    totals = [a+b for a, b in zip(totals, counts)]
    row_triangles.append((counts[1], N))
    for hit in hits:
        print("CERTIFICATE (n, kind, sites, four forward differences):", hit, flush=True)
    if N == lo or (N-lo+1) % 8 == 0 or N == hi:
        print("through", N, "cumulative", totals, flush=True)
    if monotonic() - start > 240:
        break
print("Completed inclusive rows:", lo, N, "totals:", totals)
print("Min/max triangles per row (count, N):", min(row_triangles), max(row_triangles))
```
