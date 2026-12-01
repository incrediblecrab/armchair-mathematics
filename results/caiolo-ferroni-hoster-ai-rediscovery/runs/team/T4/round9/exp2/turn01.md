```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import factorial, comb
import sympy as sp
from sympy.polys.rings import ring

def gamma(a, b, p, q):
    r = a + b
    c = [0] + [q**(j-1) for j in range(1, b+1)]

    @cache
    def gaussian(n, k, z):
        if k == 0 or k == n:
            return 1
        return gaussian(n-1, k-1, z) + z**k * gaussian(n-1, k, z)

    @cache
    def above(n, j, k, z):
        if k < j:
            return 0
        if j == 0:
            return 1 if k == 0 else z**(n-k) * gaussian(n-1, k-1, z)
        return gaussian(n-j, k-j, z)

    @cache
    def extensions(s, j):
        ordered = {j: 1}
        out = {}
        for u in range(s, r):
            nxt = defaultdict(int)
            f = factorial(u-s)
            for h, n in ordered.items():
                if isinstance(n, int):
                    weight, rem = divmod(n, f)
                    assert rem == 0
                else:
                    weight = n * sp.QQ(1, f)
                out[u, h] = weight
                if c[h] - u:
                    nxt[h] += n * (c[h] - u)
                if h < b:
                    nxt[h+1] += n * (c[b] - c[h])
            ordered = nxt
        return out

    levels = [[] for _ in range(r)]
    for i in range(a):
        for j in range(b+1):
            for s in range(j, j+a-i):
                if (j < 2 and s != j) or (isinstance(q, int) and s > c[j]):
                    continue
                levels[i+s].append((i,s,j))
    for k in range(b):
        levels[a+k].append((a,0,k))

    def incidence(old, new):
        i,s,j = old
        h,u,k = new
        if h == a:
            return above(b,j,k,q)
        if i > h or u < s or k < j:
            return 0
        return above(a,i,h,p) * extensions(s,j).get((u,k),0)

    jumps = {}
    for h in range(1,r):
        for i in range(h):
            jumps[i,h] = [
                [(v,n) for v,new in enumerate(levels[h]) if (n := incidence(old,new))]
                for old in levels[i]
            ]

    vectors, beta = [[1]], [1]
    full = (1 << (r-1)) - 1
    for m in range(1, full+1):
        h = m.bit_length()
        prev = m ^ (1 << (h-1))
        v = [0]*len(levels[h])
        for x,row in zip(vectors[prev], jumps[prev.bit_length(),h]):
            if x:
                for k,n in row:
                    v[k] += x*n
        vectors.append(v)
        beta.append(sum(v))
    for i in range(r-1):
        bit = 1 << i
        for m in range(full+1):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return tuple(g)

t = sp.symbols("t")
def certificate(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    F = P.sqf_part()
    seq = F.sturm()
    def variations(xs):
        signs = [1 if x > 0 else -1 for x in xs if x]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (P.degree(), F.degree(),
            variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.eval(0) for f in seq]),
            variations([f.LC() for f in seq]))

def chow(g,r):
    h = [0]*r
    for j,v in enumerate(g):
        for k in range(r-2*j):
            h[j+k] += v*comb(r-1-2*j,k)
    return tuple(h)

def cut_sign(g, u):
    n,d = -u.numerator,u.denominator
    v = sum(x*n**i*d**(len(g)-1-i) for i,x in enumerate(g))
    return (v>0)-(v<0)

orders = (2,3,5,8,25,64,256)
pairs = ((3,3),(3,4),(4,3),(4,5),(5,4))
grid = {}
for a,b in pairs:
    r = a+b
    hist = Counter()
    for p,q in product(orders,repeat=2):
        g = grid[a,b,p,q] = gamma(a,b,p,q)
        cert = certificate(g)
        hist[cert] += 1
        d = (r-1)//2
        if cert != (d,d,d,0,0) or min(g) <= 0:
            h = chow(g,r)
            print("EXCEPTION", (a,b,p,q), "G",g, "H",h, "H certificate",certificate(h),flush=True)
    family = [grid[a,b,p,q] for p,q in product(orders,repeat=2)]
    cut = []
    for u in sorted({Fraction(i,16)*Fraction(2)**k for i in range(16,32) for k in range(-16,17)}):
        if len(cut) < d-1 and all(cut_sign(g,u) == (-1)**(1+len(cut)) for g in family):
            cut.append(u)
    print("ranks",(a,b),"grid Sturm histogram",dict(hist),"G(2,2)",family[0],
          "common interior cuts, magnitudes",list(map(str,cut)),flush=True)
    if r == 6:
        print("minimum quadratic ratio (ratio,p,q)",min(
            (Fraction(g[1]**2,4*g[0]*g[2]),p,q)
            for (aa,bb,p,q),g in grid.items() if (aa,bb)==(a,b)),flush=True)

# Symbolic rank-six certificate, retaining both orders as independent variables.
R,u,v = ring("u,v",sp.QQ)
gs = gamma(3,3,u+2,v+2)
D = gs[1]**2-4*gs[0]*gs[2]
for name,f in zip(("g0","g1","g2","D"),(*gs,D)):
    sl = {j:c for (i,j),c in f.items() if not i}
    print(name, "shifted bidegree",tuple(max(e[k] for e in f) for k in (0,1)),
          "terms",len(f),"min",str(min(f.values())),"constant",str(f.get((0,0),0)),
          "p=2 slice min",str(min(sl.values())))
    if name != "D":
        print(name,"p=2 coefficients in ascending powers of q-2:",
              ",".join(str(sl.get(k,0)) for k in range(max(sl)+1)))
for p,q in product(orders,repeat=2):
    vals = tuple(sum(c*(p-2)**i*(q-2)**j for (i,j),c in f.items()) for f in gs)
    assert vals == grid[3,3,p,q]
print("Symbolic and integer rank-six computations agree at all 49 grid points.")
```
