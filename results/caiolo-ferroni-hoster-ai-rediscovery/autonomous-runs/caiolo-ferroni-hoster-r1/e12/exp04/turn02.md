```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

R = 9
shape = (64, 5, 5, 5)
states = list(product(range(64), range(5), range(5), range(5)))
local_rank = (0, 1, 2, 2, 3)
spans_port = (0, 0, 1, 0, 1)
covers = ((1,), (2, 3), (4,), (4,), ())
x = sp.Symbol("x")

def geometry(toggle):
    lines = ["123","456","157","247","168","348","269","359"]
    if toggle:
        lines.append("789")
    dependent = {sum(1 << (int(c)-1) for c in line) for line in lines}
    core = [min(3, s.bit_count()) - int(s in dependent) for s in range(512)]
    rk = np.empty(shape, dtype=np.int16)
    for c, a, b, d in states:
        types = (a, b, d)
        ports = sum(spans_port[t] << (6+i) for i,t in enumerate(types))
        rk[c,a,b,d] = sum(local_rank[t] for t in types) + core[c|ports] - ports.bit_count()
    assert rk[63,4,4,4] == R
    print("toggle", toggle, "joint rank of three port-spanning pairs:", int(rk[0,2,2,2]))
    assert rk[0,2,2,2] == 6-toggle

    flat = np.ones(shape, dtype=bool)
    for c,a,b,d in states:
        types = (a,b,d)
        v = rk[c,a,b,d]
        if any(rk[c|(1<<i),a,b,d] == v for i in range(6) if not c & (1<<i)):
            flat[c,a,b,d] = False
            continue
        for i,t in enumerate(types):
            if any(rk[(c,)+types[:i]+(u,)+types[i+1:]] == v for u in covers[t]):
                flat[c,a,b,d] = False
                break
    return rk, [np.flatnonzero(flat & (rk == j)) for j in range(R+1)]

def upper_sum(z, qs):
    for i in range(6):
        w = z.reshape(64 >> (i+1), 2, 1 << i, 5, 5, 5, -1)
        w[:,0] += w[:,1]
    for axis,q in enumerate(qs, 1):
        v = np.moveaxis(z, axis, 0)
        # Numbers of containing local flats for one fixed starting flat.
        v[0] += q*(q+1)*v[1] + (q+1)*v[2] + q*q*v[3] + v[4]
        v[1] += v[2] + q*v[3] + v[4]
        v[2] += v[4]
        v[3] += v[4]

def chow(levels, qs):
    n = len(states)
    p = np.zeros((n,R+1), dtype=object)
    for k,ids in enumerate(levels):
        p[ids,R-k] = (-1)**(R-k)
    for j in range(R,0,-1):
        width = max(1,R-j)
        ids = levels[j]
        assert not np.any(p[ids,width:])
        z = np.zeros((n,width), dtype=object)
        z[ids] = p[ids,:width]
        upper_sum(z.reshape(shape+(width,)), qs)
        for k in range(j):
            ids, gap = levels[k], j-k
            term = z[ids] if gap % 2 else -z[ids]
            for i in range(gap+1):
                p[ids,i:i+width] += term
    assert p[0,R] == 0
    return list(map(int,p[0,:R]))

def spanning_mobius(rk, qs):
    # Signed subset masses grouped by the closure in each deleted petal.
    masses = []
    for q in qs:
        m = [1, -q*(q+1), (q+1)*(q-1), q**3]
        masses.append(m+[-sum(m)])
    return sum((-1)**c.bit_count()*masses[0][a]*masses[1][b]*masses[2][d]
               for c,a,b,d in states if rk[c,a,b,d] == R)

def variations(s):
    v = [k for k in s if k]
    return sum(a != b for a,b in zip(v,v[1:]))

def sturm(h):
    H = sp.Poly.from_list(h[::-1], x, domain=sp.QQ)
    seq = H.sturm()
    return (variations([(-1)**p.degree()*sp.sign(p.LC()) for p in seq]),
            variations([sp.sign(p.TC()) for p in seq]),
            H.gcd(H.diff()).degree())

def gamma(h):
    g = []
    for j in range(5):
        g.append(h[j] - sum(g[i]*comb(8-2*i,j-i) for i in range(j)))
    return tuple(g)

answer = {}
sig = Counter()
for toggle in (0,1):
    rk, levels = geometry(toggle)
    for qs in product((2,3,4), repeat=3):
        h = chow(levels,qs)
        assert h == h[::-1] and h[0] == -spanning_mobius(rk,qs)
        cert = sturm(h)
        sig[cert] += 1
        g = gamma(h)
        answer[toggle,qs] = g
        if qs in ((2,2,2),(2,3,4),(4,4,4)) or cert != (8,0,0):
            print("toggle", toggle, "orders", qs, "gamma ascending", g,
                  "H Sturm V(-inf),V(0),gcd degree", cert, flush=True)

print("individual Sturm signature frequencies:", dict(sig))
print("distinct gamma polynomials:", len(set(answer.values())))
print("permuting petal orders preserves all gamma vectors:",
      all(g == answer[t,tuple(sorted(q))] for (t,q),g in answer.items()))

def scaled(g,z):
    a,b = z.numerator,z.denominator
    return sum(v*(-a)**i*b**(4-i) for i,v in enumerate(g))

gs = list(answer.values())
print("minimum gamma constant and leading coefficients:", min(g[0] for g in gs),
      min(g[4] for g in gs))
for j,z in enumerate([Fraction(1,32),Fraction(1,4),Fraction(1)],1):
    print("z =", z, "minimum (-1)^j den(z)^4 G(-z):",
          min((-1)**j*scaled(g,z) for g in gs))
```
