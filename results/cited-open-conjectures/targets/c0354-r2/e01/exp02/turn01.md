```python
from functools import cache
from itertools import product
from math import comb

S = range(8)
wt = int.bit_count
pairs = [(s, t, wt(s ^ t)) for s in S for t in range(s + 1)]

@cache
def H(m, k):
    return sum(comb(m, j) for j in range(k, m + 1))

def T(m, t):
    d = m - (m - t) % 2
    return (1 << (m - d)) * H(d, (d + t) // 2)

def minimal_tables(m, base):
    choices = [[h for h in range(5) if (x + h) % 2 == 0
                and 0 <= x + h <= 2*m] for x in base]
    feasible = [h for h in product(*choices)
                if all(h[s] + h[t] >= d for s, t, d in pairs)]
    minimal = []
    for h in sorted(feasible, key=sum):
        if not any(all(k[s] <= h[s] for s in S) for k in minimal):
            minimal.append(h)
    out = []
    for h in minimal:
        k = tuple((base[s] + h[s]) // 2 for s in S)
        active = sum(bit for bit in (1, 2, 4)
                     if any(k[s] != k[s ^ bit] for s in S))
        out.append((h, k, active))
    return out

for n, p, q in [(35, 4, 4), (38, 4, 5), (43, 4, 6)]:
    benchmarks = {x: T(x, p)*T(n-x, q) for x in range(p, n-q+1)}
    M = max(benchmarks.values())
    starts = [x for x in benchmarks if benchmarks[x] == M and (x-p) % 2 == 0]
    bulk = sorted({x-i for x in starts for i in range(4)})
    print(f"\n(n,p,q)={(n,p,q)} M={M} maximizing admissible x={starts}")
    rows = []
    for a in bulk:
        b = n-3-a
        F = minimal_tables(a, [a+p-wt(s) for s in S])
        G = minimal_tables(b, [b+q-3+wt(s) for s in S])
        split = []
        for (f, u, A), (g, v, B) in product(F, G):
            ones = min(wt(s & t) + max(0, u[s]+u[t]-a) for s,t,_ in pairs)
            zeros = min(3-wt(s | t) + max(0, v[s]+v[t]-b) for s,t,_ in pairs)
            assert ones >= p and zeros >= q
            counts = tuple(H(a, u[s])*H(b, v[s]) for s in S)
            split.append(dict(size=sum(counts), shared=wt(A & B), a=a, b=b,
                              f=f, g=g, u=u, v=v, counts=counts, minima=(ones,zeros)))
        rows.extend(split)
        best = max(r["size"] for r in split)
        print(f"  bulk={(a,b)} tables={len(F)}x{len(G)} best={best} "
              f"gap={M-best} ties_M={sum(r['size']==M for r in split)}")
    print("  total pairs:", len(rows), "strict wins:", sum(r["size"] > M for r in rows))
    for shared in range(4):
        group = [r for r in rows if r["shared"] == shared]
        if group:
            r = max(group, key=lambda x: x["size"])
            print(f"  exactly {shared} active on both sides: pairs={len(group)} "
                  f"best={r['size']} gap={M-r['size']}")
    for label, group in [("overall", rows), ("all three shared", [r for r in rows if r["shared"] == 3])]:
        if group:
            print("  best witness:", label, max(group, key=lambda r: r["size"]))
```
