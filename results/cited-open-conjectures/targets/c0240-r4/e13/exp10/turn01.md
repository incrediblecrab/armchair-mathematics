```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd
import numpy as np

H = sum(1 << i for i in range(0, 14, 2))
E = (H << 1) | 1 | (1 << 2) | (1 << 6)
FULL = (1 << 14) - 1
def rot(a, s):
    return ((a << s) | (a >> (14 - s))) & FULL

hs = [rot(H, s) for s in range(14)]
es = [rot(E, s) for s in range(14)]
marked, rest = Counter(), Counter()
for a in range(1 << 14):
    h = sum(1 << s for s in range(14) if not (a & ~hs[s]))
    e = sum(1 << s for s in range(14) if not (a & ~es[s]))
    if h or e:
        marked[h, e] += 1
    if h:
        rest[h, h & e, a.bit_count()] += 1

# In the largest hole U occurs in EVERY unmarked column. For k >= 5,
# an unmarked exceptional column therefore requires both U <= H+s and U <= E+s.
poly = defaultdict(lambda: [0]*8)
for (ha, ea), na in marked.items():
    for (hc, ec), nc in marked.items():
        a0, a1, ao = ea & hc, ha & ec, ha & hc
        if not (a0 | a1 | ao):
            continue
        for (hu, heu, d), nu in rest.items():
            m = (a0 & hu) | ((a1 & hu) << 14) | ((ao & heu) << 28)
            if m:
                poly[m][d] += na * nc * nu

M = np.array(sorted(poly), dtype=np.int64)
W = np.array([poly[int(m)] for m in M], dtype=np.int64)
target = tuple((1 << 17)*comb(7, j) for j in range(8))
def tup(a):
    return tuple(map(int, a))
def ev(a, x):
    v = 0
    for c in reversed(a):
        v = x*v + int(c)
    return v

print("eligible triples by |U|:", tup(W.sum(axis=0)))
print("merged masks:", len(M), "uniform difference l1 bound:", int(W.sum()) + sum(target))
assert int(W.sum()) + sum(target) < (1 << 36)

# Independent lower certificates: a marked star, and A arbitrary on odd
# rows with at most one even row, all other columns contained in H.
assert tup(W[(M & 1) != 0].sum(axis=0)) == target
lines = [es[s] & H for s in range(0, 14, 2)]
for i, j in combinations(range(0, 14, 2), 2):
    assert sum(((L >> i) & (L >> j) & 1) for L in lines) == 1
assert tuple((1 << 7)*8*(1 << 7)*comb(7, d) for d in range(8)) == target

# Six sectors: (exceptional position tag, row-shift parity).
# Vertices confined to different sectors cannot belong to one clique.
sectors = [rot(H, p) << (14*t) for t in range(3) for p in (0, 1)]
confined = [[int(i) for i in np.flatnonzero((M & ~s) == 0)] for s in sectors]
multi = np.ones(len(M), dtype=bool)
for ids in confined:
    multi[ids] = False
MM, WW = M[multi], W[multi]
print("confined counts by sector, multisector count:", list(map(len, confined)), len(MM))
print("confined mask sizes:", [dict(Counter(int(M[i]).bit_count() for i in ids)) for ids in confined])

# Each record is a polynomial UPPER bound, not a purported clique weight.
cases = [("no confined mask", tup(WW.sum(axis=0)))]
for i, m in enumerate(map(int, M)):
    if m.bit_count() == 1:
        cases.append((("singleton star", m.bit_length()-1), tup(W[(M & m) != 0].sum(axis=0))))

for sec, ids in enumerate(confined):
    ids = [i for i in ids if int(M[i]).bit_count() > 1]
    def visit(start, chosen, candidates, fixed):
        for j in range(start, len(ids)):
            i, m = ids[j], int(M[ids[j]])
            if any(not (m & q) for q in chosen):
                continue
            ch = chosen + (m,)
            cand = candidates[(MM[candidates] & m) != 0]
            f = fixed + W[i]
            ub = tup(f + WW[cand].sum(axis=0))
            cases.append((("sector", sec, tuple(q >> (14*(sec//2)) for q in ch)), ub))
            visit(j+1, ch, cand, f)
    visit(0, (), np.arange(len(MM)), np.zeros(8, dtype=np.int64))

ks = [k for k in range(5, 40) if gcd(k, 14) == 1]
print("upper-bound cases:", len(cases), "distinct polynomials:", len(set(p for _, p in cases)))
print("cases identically equal to target by type:",
      dict(Counter(key[0] if isinstance(key, tuple) else key for key, p in cases if p == target)))
for k in ks:
    x = (1 << (k-2)) - 1
    t = ev(target, x)
    assert t == 1 << (7*k+3)
    diffs = [(ev(p, x)-t, i) for i, (_, p) in enumerate(cases)]
    excess, idx = max(diffs)
    pos = sum(d > 0 for d, _ in diffs)
    print("k, maximum upper excess, unresolved cases, tight bounds:", k, excess, pos,
          sum(d == 0 for d, _ in diffs))
    if pos and k in (5, 39):
        print("worst unresolved:", cases[idx])
print("no-confined upper at k=5:", ev(cases[0][1], 7), "target:", ev(target, 7))
print("coefficientwise dominated cases:", sum(all(c <= t for c,t in zip(p,target)) for _,p in cases))
```
