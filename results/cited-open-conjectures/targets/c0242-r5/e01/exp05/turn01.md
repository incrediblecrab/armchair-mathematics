```python
from collections import Counter
from math import comb
import sympy as s

X, H = s.symbols("X H")

def offsets(b):
    return (0, 1, 3, 4, b, b+1, b+3, b+4)

def times_linear(a, c):
    return [u + c*v for u, v in zip([0] + a, a + [0])]

def stencil(b, h):
    R = set(offsets(b))
    L = b + 4
    domain = s.ZZ if isinstance(h, int) else s.ZZ[H]
    # At descending step r, tail is the product over i=r+1,...,L.
    tail, acc = [1], [(-1)**L]
    for r in range(L-1, -1, -1):
        tail = times_linear(tail, h+r+1)
        acc = times_linear(acc, -h-r)
        if r in R:
            sign = (-1)**r
            acc = [u + sign*v for u, v in zip(acc, tail)]
    return s.Poly.from_list(list(reversed(acc)), X, domain=domain)

def normalized_moments(b, h, m):
    R = offsets(b)
    L = b+4
    w = [s.Integer(1)]
    for r in range(L):
        w.append(w[-1] * (m-h-r) / (m+h+r+1))
    # Divide centered moments by (-1)^(m+h) binom(2m,m+h).
    return [sum((-1)**r * w[r] * ((h+r)**j + (-h-r)**j) for r in R)
            for j in range(15)]

for b in range(5, 24, 2):
    stats = Counter()
    hits = []
    for h in range(1, 257):
        p = stencil(b, h)
        if h == 1:
            for t in (h+b+3, h+b+4, h+b+11):
                direct = sum((-1)**r * comb(2*t, t+h+r) for r in offsets(b))
                den = s.prod(t+h+i for i in range(1, b+5))
                assert p.eval(t)*comb(2*t, t+h) == direct*den
        g = p.primitive()[1].gcd(p.shift(-1).primitive()[1])
        stats[(p.degree(), g.degree())] += 1
        if g.degree():
            for m in g.ground_roots():
                if m.is_Integer and m >= max(4097, h+b+4):
                    m = int(m)
                    mom = normalized_moments(b, h, m)
                    assert mom[:4] == [0]*4
                    hits.append((h, m, next(j for j, v in enumerate(mom) if v), mom[:4]))
    print("b", b, "h=1..256 (deg P,deg gcd):", dict(stats), "hits:", hits, flush=True)

# Eliminate X for the shortest stencil, keeping H symbolic.
p = stencil(5, H)
content, prim = p.primitive()
res = s.Poly(prim.resultant(prim.shift(-1)), H, domain=s.QQ)
print("b=5 symbolic content:", s.factor(content), "primitive resultant degree:", res.degree())
if not res.is_zero:
    print("rational zeros of primitive resultant:", res.ground_roots())
    print("factor degrees, multiplicities:", [(f.degree(), e) for f,e in res.factor_list()[1]])
```
