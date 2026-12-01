```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations, product
from math import comb, factorial, gcd, prod
import sympy as sp

r, n = 7, 15
N = factorial(n)
x = sp.Symbol("x")

@cache
def run(a):
    return prod(F(v, s) for v, s in zip(a, accumulate(a)))

@cache
def row(a):
    exact, g = {}, [0]*4
    for s in range(32):
        if s & (s << 1):
            continue
        b = [0] + [j+1 for j in range(5) if s >> j & 1] + [7]
        z = N * prod(run(a[i:j]) for i,j in zip(b,b[1:]))
        assert z.denominator == 1
        exact[s] = int(z) - sum(v for u,v in exact.items() if u & s == u)
        assert exact[s] > 0
        g[s.bit_count()] += exact[s]
    return tuple(g)

def poly(g, negate=False):
    return sp.Poly.from_list([v*(-1 if negate else 1)**i
                              for i,v in enumerate(g)][::-1], x, domain=sp.ZZ)

def isolate(a, digits):
    g = row(a)
    q = poly(tuple(v//gcd(*g) for v in g), True)
    boxes = q.intervals(eps=sp.Rational(1,10**digits))
    assert len(boxes) == 3 and all(m == 1 for _,m in boxes)
    return [tuple(map(F,b)) for b,m in boxes]

boxes = {}
for inner in combinations(range(2,n),5):
    u = (0,1)+inner+(n,)
    a = tuple(j-i for i,j in zip(u,u[1:]))
    boxes[a] = isolate(a,10)

conflicts = []
for j in (0,1):
    for a, ab in boxes.items():
        for b, bb in boxes.items():
            l,h = ab[j],bb[j+1]
            if l[1] < h[0]:
                continue
            if l[0] <= h[1]:
                l,h = isolate(a,25)[j],isolate(b,25)[j+1]
                if l[1] < h[0]:
                    continue
                if l[0] <= h[1]:
                    g = sp.gcd(poly(row(a),True), poly(row(b),True))
                    assert g.count_roots(max(l[0],h[0]),min(l[1],h[1])) == 1
            conflicts.append((j+1,a,b))
ids = sorted({a for j,l,h in conflicts for a in (l,h)})
print("all ordered incompatible pairs by gap", Counter(j for j,a,b in conflicts),
      "distinct left/right/total", len({a for _,a,_ in conflicts}),
      len({b for _,_,b in conflicts}), len(ids), flush=True)
if len(conflicts) <= 25:
    print("pairs as indices in sorted witness list",
          [(ids.index(a),ids.index(b)) for _,a,b in conflicts], flush=True)

def nested(a):
    zero = (0,)*r
    @cache
    def rk_cl(u):
        # The largest minimizing prefix consists entirely of closure elements.
        m = sum(u)
        vals = [m] + [m+j-p for j,p in enumerate(accumulate(u),1)]
        h = min(vals)
        J = max(j for j,v in enumerate(vals) if v == h)
        return h, a[:J] + u[J:]
    level = {zero: Counter({():1})}
    for depth in range(r):
        nxt = {}
        for u,cat in level.items():
            covers = Counter()
            for i,v in enumerate(u):
                if v == a[i]:
                    continue
                h,w = rk_cl(u[:i]+(v+1,)+u[i+1:])
                assert h == depth+1
                covers[w] += a[i]-v
            for w,lifts in covers.items():
                delta = sum(w)-sum(u)
                assert lifts % delta == 0
                c = nxt.setdefault(w,Counter())
                for prefix,m in cat.items():
                    c[prefix+(delta,)] += (lifts//delta)*m
        level = nxt
    cat = level[a]
    assert cat[a] > 0
    raw = [sum(m*row(b)[j] for b,m in cat.items()) for j in range(4)]
    assert all(v % N == 0 for v in raw)
    g = tuple(v//N for v in raw)
    H = tuple(sum(v*comb(6-2*j,i-j) for j,v in enumerate(g)
                  if 0 <= i-j <= 6-2*j) for i in range(7))

    # Independent augmented-flat recursion, on orbits of subflats of a fixed flat.
    flats = {}
    for u in product(*(range(v+1) for v in a)):
        h,w = rk_cl(u)
        if w == u:
            flats[u] = h
    aug = {}
    for u in sorted(flats,key=sum):
        h = flats[u]
        if h == 0:
            aug[u] = [1]
            continue
        z = [0]*(h+1)
        for v in product(*(range(i+1) for i in u)):
            if v not in aug:
                continue
            gap = h-flats[v]
            c = -(-1)**gap * prod(comb(b,k) for b,k in zip(u,v))
            for k,coef in enumerate(aug[v]):
                for i in range(gap+1):
                    z[k+i] += c*coef
        aug[u] = z
    chk = [0]*8
    for u,z in aug.items():
        gap = r-flats[u]
        c = (-1)**gap * prod(comb(b,k) for b,k in zip(a,u))
        for i,v in enumerate(z):
            chk[i+gap] += c*v
    assert tuple(chk) == H+(0,)
    p = poly(g)
    seq = p.sqf_part().sturm()
    def V(seq):
        signs = [sp.sign(z) for z in seq if z != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    sturm = (p.sqf_part().degree(), V(q.LC()*(-1)**q.degree() for q in seq),
             V(q.eval(0) for q in seq), V(q.LC() for q in seq))
    return g,H,sturm,cat[a],sum(cat.values())

stats = Counter()
ratios = []
for i,a in enumerate(ids):
    g,H,sturm,m,total = nested(a)
    stats[sturm] += 1
    ratios.append((F(m,total),a))
    if len(ids) <= 35 or sturm != (3,3,0,0):
        print(i, a, "G",g,"H*",H,"witness/total flags",(m,total), flush=True)
print("histogram (squarefree degree,V(-inf),V(0),V(+inf))",stats,
      "min/max witness flag proportion", min(ratios),max(ratios))
```
