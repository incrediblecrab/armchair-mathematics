```python
from collections import defaultdict
from fractions import Fraction
from math import factorial, lcm
from operator import mul

def experiment(N, all_sources):
    parts = [tuple(p for p in range(N, 0, -1) if b & (1 << (p-1)))
             for b in range(1 << N)]
    size = list(map(sum, parts))
    R = size[-1]
    D = lcm(*range(1, R+1))

    # Group covers by the shifted cell added, then sweep in row-major order.
    # Each inclusion has exactly one path adding its difference in this order.
    by_cell = defaultdict(list)
    for b, lam in enumerate(parts):
        for i, p in enumerate(lam):
            if p > 1 and b & (1 << (p-2)):
                continue
            a = b ^ (1 << (p-1))
            if p > 1:
                a |= 1 << (p-2)
            by_cell[i, i+p-1].append((a, b))
    edges = [edge for cell in sorted(by_cell) for edge in by_cell[cell]]

    def strict_sum(c):
        z = c.copy()
        for a, b in edges:
            z[b] += z[a]
        return [v-u for v, u in zip(z, c)]

    # For the three N=13 sources, also check higher coefficients directly
    # from the same C_k, using W[j][k-j] = R! * [t^j] binom(t,k).
    F = factorial(R)
    W = [[] for _ in range(R+1)]
    if not all_sources:
        stirling = [1]
        for k in range(1, R+1):
            stirling = [(stirling[j-1] if j else 0)
                        - (k-1)*(stirling[j] if j < k else 0)
                        for j in range(k+1)]
            for j in range(1, k+1):
                W[j].append(stirling[j] * (F // factorial(k)))

    def new_stats():
        return dict(line=[0, 0, 0], powers=[0, 0, 0], minpos=None,
                    connected_zero=0, disconnected_nonzero=0,
                    unexpected_zero_pattern=0)

    stats = defaultdict(new_stats)
    witness = {}
    sources = (range(1 << N) if all_sources else
               [sum(1 << (p-1) for p in range(1, 2*s, 2)) for s in (3, 4, 5)])

    for a in sources:
        mu = parts[a]
        group = "all sources" if all_sources else str(mu)
        proper = [b for b, lam in enumerate(parts)
                  if b != a and len(lam) >= len(mu)
                  and all(x <= y for x, y in zip(mu, lam))]
        c = [0] * len(parts)
        c[a] = 1
        L = [0] * len(parts)
        history = []
        for k in range(1, R-size[a]+1):
            c = strict_sum(c)
            if k == 1:
                assert all(c[b] == 1 for b in proper) and sum(c) == len(proper)
            history.append(c)
            w = (D // k) * (1 if k % 2 else -1)
            for b in proper:
                L[b] += w * c[b]

        for b in proper:
            lam = parts[b]
            m = size[b] - size[a]
            rows = [(i, i + (mu[i] if i < len(mu) else 0), i+p-1)
                    for i, p in enumerate(lam) if i >= len(mu) or p > mu[i]]
            overlaps = [min(h, H)-max(l, t)+1 if r == i+1 else 0
                        for (i,l,h), (r,t,H) in zip(rows, rows[1:])]
            components = 1 + sum(o < 1 for o in overlaps)
            priority = (len(lam)-len(mu) >= 3 and
                        len({h for _,_,h in rows}) >= 3 and
                        all(o >= 2 for o in overlaps))
            groups = [stats[group]]
            if priority and not all_sources:
                groups.append(stats[group + " priority"])
            v = L[b]
            for g in groups:
                g["line"][1 + (v > 0) - (v < 0)] += 1
                g["connected_zero"] += (components == 1 and v == 0)
                g["disconnected_nonzero"] += (components > 1 and v != 0)
                if v > 0:
                    key = (v, mu, lam)
                    if g["minpos"] is None or key < g["minpos"]:
                        g["minpos"] = key

            def retain(j, coeff):
                key = (not priority, m, j, mu, lam)
                if group not in witness or key < witness[group][0]:
                    witness[group] = (key, coeff, [h[b] for h in history[:m]])

            if v < 0:
                retain(1, Fraction(v, D))
            if not all_sources:
                C = [h[b] for h in history[:m]]
                assert C[0] == 1 and C[-1] > 0
                for j in range(1, m+1):
                    u = sum(map(mul, C[j-1:], W[j]))
                    if j == 1:
                        assert u*D == v*F
                    for g in groups:
                        g["powers"][1 + (u > 0) - (u < 0)] += 1
                        g["unexpected_zero_pattern"] += ((u == 0) != (j < components))
                    if u < 0:
                        retain(j, Fraction(u, F))

    print("N =", N, "; signs in order (negative, zero, positive); proper intervals only")
    for group, g in stats.items():
        best = g["minpos"]
        print(group, "intervals", sum(g["line"]), "linear", g["line"],
              "connected zeros", g["connected_zero"],
              "disconnected nonzeros", g["disconnected_nonzero"],
              "smallest positive (value, mu, lambda)",
              (str(Fraction(best[0], D)), *best[1:]) if best else None)
        if not all_sources:
            print("  coefficients in degrees 1..m", g["powers"],
                  "departures from zero iff degree < components", g["unexpected_zero_pattern"])
    for group, (key, coeff, C) in witness.items():
        _, m, j, mu, lam = key
        print("NEGATIVE CERTIFICATE", "mu", mu, "lambda", lam, "m", m,
              "degree", j, "coefficient", coeff, "C_1..C_m", C)
    print(flush=True)

experiment(9, True)
experiment(13, False)
```
