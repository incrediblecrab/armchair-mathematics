```python
from functools import cache
from itertools import accumulate, combinations, product
from collections import Counter
from math import comb, prod
import sympy as sp

@cache
def orbit(m):
    p = [tuple(sorted(m[i:i+2])) for i in (0, 2, 4, 6)]
    return sum(sorted(p[:2]) + sorted(p[2:]), ())

bases = [b for b in range(256) if b.bit_count() == 4 and b not in (15, 51, 195, 60, 204)]
rk = [max((s & b).bit_count() for b in bases) for s in range(256)]

@cache
def corank(d):
    s = sum(1 << i for i, a in enumerate(d) if a)
    if any(a == 1 and rk[s ^ (1 << i)] < rk[s] for i, a in enumerate(d)):
        return -1
    return sum(d) - rk[s]

@cache
def U(d):
    k = corank(d)
    if k == 0:
        assert not any(d)
        return (1,)
    assert k > 0
    weights = Counter()
    for e in product(*(range(a+1) for a in d)):
        if e == d:
            continue
        c = orbit(e)
        if corank(c) >= 0:
            weights[c] += prod(comb(a,b) for a,b in zip(d,e))
    v = [0]*(k+2)
    v[k], v[k+1] = 1, -1
    for c, w in weights.items():
        shift = k - corank(c) + 1
        assert shift >= 2
        for i, h in enumerate(U(c)):
            v[i] -= w*h
            v[i+shift] += w*h
    u = tuple(accumulate(v))
    assert u[k:] == (0,0) and u[:k] == u[:k][::-1]
    return u[:k]

binary = {orbit(m) for m in product((1,2), repeat=8)}
long = set()
for n in (1,2):
    for pos in combinations(range(8), n):
        for lengths in product((3,5,8), repeat=n):
            m = [1]*8
            for i,a in zip(pos,lengths):
                m[i] = a
            long.add(orbit(tuple(m)))
assert (len(binary), len(long)) == (36,39)

t = sp.symbols("t")
def variations(v):
    s = [int(sp.sign(a)) for a in v if a]
    return sum(i != j for i,j in zip(s,s[1:]))

counts, hits = Counter(), []
print("m | gamma constant first | square-free degree | V(-inf),V(0)", flush=True)
for m in sorted(binary | long, key=lambda a: (sum(a),a)):
    r = corank(m)
    h = [(-1)**r * a for a in U(m)]
    assert h[0] == sum((-1)**(4-rk[s])*prod(m[i] for i in range(8) if s>>i&1)
                        for s in range(256) if rk[s] == s.bit_count())
    g = []
    for j in range((r-1)//2+1):
        a = h[j]
        g.append(a)
        for k in range(r-2*j):
            h[j+k] -= a*comb(r-1-2*j,k)
    assert not any(h) and g[0] > 0 and min(g) >= 0
    p = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    L = variations([f.LC()*(-1)**f.degree() for f in chain])
    Z = variations([f.eval(0) for f in chain])
    print("".join(map(str,m)), tuple(g), sf.degree(), (L,Z), flush=True)
    counts[r,p.degree(),sf.degree(),L,Z] += 1
    if L-Z != sf.degree():
        hits.append((m,g,L,Z))
print("Counts (r,deg,sqfdeg,L,Z):", sorted(counts.items()))
print("Deficits:", hits)
```
