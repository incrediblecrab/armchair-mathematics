```python
from itertools import combinations
from functools import cache
from collections import Counter
import sympy as sp

edges = list(combinations(range(4), 2))
gr = {}
for a in range(64):
    adj = [{v} for v in range(4)]
    for i, (v, w) in enumerate(edges):
        if a >> i & 1:
            adj[v].add(w)
            adj[w].add(v)
    for w in range(4):
        for v in range(4):
            if w in adj[v]:
                adj[v] |= adj[w]
    gr[a] = 4 - len(set(map(frozenset, adj)))
core_rank = [gr[m & 63] + min(2, (m >> 6).bit_count()) for m in range(1024)]
flats = [a for a in range(1024)
         if all(core_rank[a | (1 << i)] > core_rank[a]
                for i in range(10) if not a >> i & 1)]

def labelled(r, k):
    full = (1 << (10+k)) - 1
    rk = {a | (b << 10): core_rank[a] + b.bit_count()
          for a in flats for b in range(1 << k)}
    cand = [a for a in rk if a != full and rk[a] >= r]
    return full, rk, cand

# Independent conflict-graph count. Branch directly on labelled vertices,
# without coatom types, matching formulas or a gamma-polynomial table.
for r, k, expected in ((7,3,19), (7,4,3047003), (9,5,21),
                       (9,6,75881313), (11,7,23), (11,8,2003713315)):
    full, rk, cand = labelled(r, k)
    cand.sort(key=lambda a: ((k-(a >> 10).bit_count()), a & 1023, a >> 10))
    n = len(cand)
    after = [sum(1 << j for j in range(i+1, n)
                 if rk[a & cand[j]] <= r-2) for i,a in enumerate(cand)]
    @cache
    def count(mask):
        if not mask:
            return 1
        v = mask & -mask
        return count(mask ^ v) + count(mask & after[v.bit_length()-1])
    total = count((1 << n)-1)
    print("labelled graph", (r,k), n, total, "DP states", count.cache_info().currsize, flush=True)
    assert total == expected
    count.cache_clear()

# A mixed rank-7 erection: two graphic matching coatoms share an omitted
# Boolean element, a triangle coatom omits another, and a Boolean pair is used.
r, k = 7, 4
full, rk, cand = labelled(r, k)
def mask(es):
    return sum(1 << edges.index(tuple(sorted(e))) for e in es)
p1 = mask([(0,1),(2,3)])
p2 = mask([(0,2),(1,3)])
tri = mask([(0,1),(0,2),(1,2)])
def H(graphic, line, missing):
    return graphic | (line << 6) | ((15 ^ missing) << 10)
chosen = [H(63,0,0), H(p1,15,1), H(p2,15,1), H(tri,15,2), H(63,15,12)]
assert set(chosen) <= set(cand)
assert all(rk[a & b] <= r-2 for a,b in combinations(chosen,2))
ranks = {a:j for a,j in rk.items()
         if j <= r-2 or (j == r-1 and not any(a & h == a for h in chosen))}
ranks.update(dict.fromkeys(chosen,r-1))
ranks[full] = r
F = sorted(ranks, key=ranks.get)
rr = [ranks[a] for a in F]
N = len(F)
sup = [[j for j in range(i+1,N) if a & F[j] == a] for i,a in enumerate(F)]

# Work directly with the paper's mu, (chi^rev)^sgn, division by x-1,
# and the bottom row of H* bar(kappa) = -I. No use of A, Z, or corrections.
hp = [[0] * max(1,j) for j in rr]
hp[0] = [1]
for i in range(N):
    upper = [i] + sup[i]
    mu = {j:0 for j in upper}
    chi_rev = {j:[0]*(rr[j]-rr[i]+1) for j in upper}
    mu[i] = 1
    for u in upper:
        v = mu[u]
        e = rr[u]-rr[i]
        chi_rev[u][e] += v
        for j in sup[u]:
            mu[j] -= v
            chi_rev[j][e] += v
    for j in sup[i]:
        c = chi_rev[j]
        gap = rr[j]-rr[i]
        sign = (-1)**gap
        z = 0
        for b in range(gap):
            z -= sign*c[b]
            for a,h in enumerate(hp[i]):
                hp[j][a+b] += h*z
        assert z == sign*c[-1]
x = sp.symbols("x")
p = sp.Poly.from_list(hp[-1][::-1], x, domain=sp.QQ)
seq = p.sturm()
def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs, signs[1:]))
print("mixed hyperplane masks:", chosen)
print("erection flat counts:", sorted(Counter(rr).items()))
print("direct H* ascending:", hp[-1])
print("gcd degree:", p.gcd(p.diff()).degree(), "Sturm variations (-oo,0,+oo):",
      (variations([sp.sign(q.LC())*(-1)**q.degree() for q in seq]),
       variations([sp.sign(q.eval(0)) for q in seq]),
       variations([sp.sign(q.LC()) for q in seq])))
```
