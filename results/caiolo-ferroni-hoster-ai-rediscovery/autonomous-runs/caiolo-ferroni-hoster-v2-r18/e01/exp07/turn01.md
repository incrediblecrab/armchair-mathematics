```python
from math import comb
from functools import cache
from fractions import Fraction
import sympy as sp

x = sp.Symbol("x")

@cache
def stir(i, k):
    if k == i:
        return 1
    if k < 1 or k > i:
        return 0
    return stir(i - 1, k - 1) + k * stir(i - 1, k)

def chow(types, count, r):
    # A_st=(-x)^d, B_st=(-1)^d, K=A^{-1}B is the dual kernel.
    # Hence ((xA-B)/(x-1)) H*=A. Solve its top column.
    done = []
    for u, s in sorted(types, reverse=True):
        D = r - u
        delta = [0] * (D + 1)
        for v, t, h in done:
            d = v - u
            if not d:
                continue
            c = count(s, t)
            if not c:
                continue
            if not d % 2:
                c = -c
            for j, a in enumerate(h):
                z = c * a
                delta[j] += z
                delta[j + d + 1] -= z
        z = (-1)**(D + 1)  # RHS minus the unique top-flat term
        h = []
        for j in range(D):
            z += delta[j]
            h.append(z)
        done.append((u, s, h))
    assert u == 0 and h == h[::-1] and min(h) > 0
    return tuple(h)

@cache
def split(p, n, r):
    assert 1 <= r <= p + n - 1
    types = [(a+b, (p-a, n-b))
             for a in range(min(r, p))
             for b in range(min(n+1, r-a))]
    def count(s, t):
        i, j = s
        k, l = t
        return (stir(i, k) * comb(j, l) * k**(j-l)
                if k <= i and l <= j else 0)
    return chow(types, count, r)

@cache
def arm(m, n, tip, r):
    assert m >= 2 and 1 <= r <= n + 1
    types = [(i, (0, i)) for i in range(min(n+1, r))]
    types += [(i+1, (1, i)) for i in range(int(not tip), min(n+1, r-1))]
    def count(s, t):
        a, i = s
        b, j = t
        if a > b or i > j:
            return 0
        return comb(n-i, j-i) * (m**(j-i) if b == 0 else 1)
    return chow(types, count, r)

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i] - sum(a*comb(d-2*j, i-j) for j, a in enumerate(g)))
    assert min(g) > 0
    return tuple(g)

assert split(4, 0, 3) == (6, 18, 6)
assert split(1, 4, 3) == (3, 11, 3)
for n in range(6, 14):
    for r in {7, n+1}:
        assert split(2, n, r) == arm(2, n, True, r)

def diff(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a, b in zip(v, v[1:])]
    return out

def transpose(a):
    return list(map(list, zip(*a)))

def newton(a):
    return transpose([diff(col) for col in transpose([diff(row) for row in a])])

def extend(v, size):
    c = diff(v)
    return [sum(a*comb(i, j) for j, a in enumerate(c) if j <= i)
            for i in range(size)]

def extend_grid(a, I, J):
    return transpose([extend(col, I) for col in transpose([extend(row, J) for row in a])])

def disc(g):
    a, b, c, d = g
    return b*b*c*c - 4*d*b**3 - 4*a*c**3 - 27*(a*d)**2 + 18*a*b*c*d

# Bounds for proper rank <=6: a split flag uses <=12 nonsingleton
# clique vertices (including vertices attached to leaves) and <=6 leaves.
# An arm flag uses <=6 arms, with <=6 powers of m.
regions = [(f"p={p},n>={9-p}", 0, 6,
            lambda i,j,p=p: split(p, 9-p+j, 7)) for p in range(1,9)]
regions += [("p>=9,n>=0", 12, 6, lambda i,j: split(9+i, j, 7))]
regions += [(f"tip={tip},m>=2,n>=6", 6, 6,
             lambda i,j,tip=tip: arm(2+i, 6+j, tip, 7)) for tip in (False, True)]

vectors = []
bases = []
for name, di, dj, get in regions:
    grid = [[gamma(get(i,j)) for j in range(dj+1)] for i in range(di+1)]
    gs = [[[g[k] for g in row] for row in grid] for k in range(4)]
    coeff = [newton(a) for a in gs]
    vec = [tuple(a[i][j] for a in coeff) for i in range(di+1) for j in range(dj+1)]
    vectors += [v for v in vec if any(v)]
    bases.append(grid[0][0])
    I, J = 4*di+1, 4*dj+1
    ext = [extend_grid(a, I, J) for a in gs]
    for i,j in {(I-1,J-1), (min(I-1,di+1),dj+1)}:
        assert tuple(a[i][j] for a in ext) == gamma(get(i,j))
    dc = newton([[disc(tuple(a[i][j] for a in ext)) for j in range(J)] for i in range(I)])
    vals = [v for row in dc for v in row]
    print(name, "D(base), min Newton(D), #negative, #positive:",
          vals[0], min(vals), sum(t<0 for t in vals), sum(t>0 for t in vals))
    if name.startswith("p=3,"):
        print("p=3 gamma Newton rows, origin n=6:", [a[0] for a in coeff])

def ev(v, f):
    a,b,c,d = v
    t,q = f.numerator, f.denominator
    return a*q**3 + b*t*q*q + c*t*t*q + d*t**3

fracs = sorted({Fraction(-i,j) for i in range(1,25) for j in range(1,101)},
               key=lambda z:(abs(z.numerator)+z.denominator, z))
pos, neg = [], []
for f in fracs:
    s = 1 if ev(bases[0],f) > 0 else -1
    if all(s*ev(v,f)>=0 for v in vectors) and all(s*ev(v,f)>0 for v in bases):
        (pos if s==1 else neg).append(f)
pair = next(((f,h) for f in pos for h in neg if f<h), None)
print("common cubic separators (positive then negative):", pair)
if pair:
    for s, f in zip((1,-1), pair):
        print(f, "min signed Newton coefficient, min signed base:",
              min(s*ev(v,f) for v in vectors), min(s*ev(v,f) for v in bases))
for name,h in [("split(3,6)",split(3,6,7)), ("tipped(2,7)",arm(2,7,True,7)),
               ("tipless(2,7)",arm(2,7,False,7))]:
    print(name,"rank 7 H*, gamma:",h,gamma(h))

def variations(signs):
    s = [z for z in signs if z]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm_negative(h):
    f = sp.Poly.from_list(list(reversed(h)), gens=x, domain=sp.ZZ).sqf_part()
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        a,b = seq[-2:]
        c = a.prem(b)
        assert not c.is_zero
        # The Sturm remainder may only be rescaled by a positive factor.
        if b.LC() > 0 or (a.degree()-b.degree()+1)%2 == 0:
            c = -c
        seq.append(c.primitive()[1])
    v = variations([sp.sign(p.LC())*(-1)**p.degree() for p in seq])
    w = variations([sp.sign(p.nth(0)) for p in seq])
    return int(f.degree()), v, w

nchecks = [0,0]
repeated = [0,0]
for r in range(8, 23):
    cases = [(0, ("split",p,r+1-p), split(p,r+1-p,r))
             for p in sorted(set(range(1, min(9,r+2))) | {r+1})]
    cases += [(1, ("arm",m,r-1,tip), arm(m,r-1,tip,r))
              for m in (2,3,4,5,6,7,8,12,32,256) for tip in (False,True)]
    for group, key, h in cases:
        deg, v, w = sturm_negative(h)
        nchecks[group] += 1
        repeated[group] += deg < len(h)-1
        if v-w != deg:
            print("COUNTEREXAMPLE:",key,"rank",r,"H* ascending",h,
                  "squarefree degree and Sturm variations",deg,v,w,flush=True)
            raise SystemExit
        if r in (8,16,22) and key in {("split",3,r-2),("arm",32,r-1,False)}:
            print("natural example:",key,"sqf degree,V(-inf),V(0):",deg,v,w)
print("natural-rank Sturm checks passed [split,arms]:", nchecks,
      "with repeated roots:",repeated)
```
