```python
from collections import Counter, defaultdict
from functools import lru_cache
import sympy as S

# Bit u of a table is 1 iff the output at input assignment u is negative.
layers = [sum(1 << u for u in range(16) if u.bit_count() == j)
          for j in range(5)]
pos = [sum(1 << u for u in range(16) if (s & u).bit_count() % 2 == 0)
       for s in range(16)]
level = [[s for s in range(16) if s.bit_count() == d] for d in range(5)]
groups = [defaultdict(dict) for _ in range(5)]
sizes = [Counter() for _ in range(5)]
best4, best5 = {}, {}
hist4 = Counter()
for t in range(1 << 16):
    w = [2*(t & m).bit_count() - t.bit_count() for m in pos]
    deg = max((s.bit_count() for s in range(1,16) if w[s]), default=0)
    a = tuple((t & m).bit_count() for m in layers)
    hist4[deg] += 1
    if a not in best4 or deg < best4[a][0]:
        best4[a] = (deg,t)
    for d in range(deg,5):
        key = tuple(w[s] for s in level[d])
        groups[d][key].setdefault(a,t)
        sizes[d][key] += 1

# In the fifth bit, the Walsh coefficients containing that bit are
# proportional to differences of the corresponding cofactor coefficients.
cum5 = []
for d in range(5):
    cum5.append(sum(v*v for v in sizes[d].values()))
    for g in groups[d].values():
        for a,t in g.items():
            for b,u in g.items():
                c = (a[0],) + tuple(a[j]+b[j-1] for j in range(1,5)) + (b[4],)
                best5.setdefault(c,(d,t | (u << 16)))
print("4-bit table counts by exact degree:", sorted(hist4.items()))
print("5-bit table counts by degree <= d, d=0..4:", cum5)

x = S.symbols("x")
def poly(e):
    return S.Poly(e,x,domain=S.QQ)
X = poly(x)

def variation(seq,z):
    signs = [S.sign(v) for f in seq if (v := f.eval(z)) != 0]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm_index(a,b):
    b = b.rem(a)
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        a,b = b,-a.rem(b)
    return variation(seq,0)-variation(seq,1)

@lru_cache(None)
def winning_roots(coeffs,d):
    h = S.Poly.from_list(coeffs,gens=x,domain=S.QQ)
    e = h-X
    if e.is_zero:
        assert d >= 1  # h'=1, no strict win
        return 0
    a = e.sqf_part()
    for z in [0,1]:
        if a.eval(z) == 0:
            a = a.exquo(X-z)
    q = h.diff()**2-d
    a = a.exquo(a.gcd(q))  # equality is not a win
    if a.degree() <= 0:
        return 0
    roots = sturm_index(a,a.diff())
    signed = sturm_index(a,a.diff()*q)  # sum of sign(q) over those roots
    assert (roots+signed)%2 == 0 and -roots <= signed <= roots
    return (roots+signed)//2

for n,best in [(4,best4),(5,best5)]:
    basis = [X**j*(1-X)**(n-j) for j in range(n+1)]
    checked, wins = Counter(), []
    for c,(d,t) in best.items():
        if d == n:  # excluded by the full-input score bound
            continue
        h = sum((v*b for v,b in zip(c,basis)),poly(0))
        assert h.is_zero or h.degree() <= d
        checked[d] += 1
        k = winning_roots(tuple(h.all_coeffs()),d)
        if k:
            wins.append((d,c,hex(t),str(h.as_expr()),k))
    print("n =",n,"profiles tested by minimum degree:",sorted(checked.items()))
    print("winning profiles:",len(wins),"first 20:",wins[:20])
```
