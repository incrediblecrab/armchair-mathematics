```python
from math import comb
from fractions import Fraction
from functools import cache
import sympy as sp

@cache
def S(i,k):
    if i == k: return 1
    if not 1 <= k < i: return 0
    return S(i-1,k-1) + k*S(i-1,k)

@cache
def H(kind,p,n,r):
    if kind == "split":
        assert r <= p+n-1
        types = [(a+b,p-a,n-b) for a in range(min(r,p))
                 for b in range(min(n+1,r-a))]
        def count(i,j,k,l):
            return S(i,k)*comb(j,l)*k**(j-l) if k<=i and l<=j else 0
    else:
        assert p >= 2 and r <= n+1
        types = [(j,0,j) for j in range(min(n+1,r))]
        types += [(j+1,1,j) for j in range(int(kind=="tipless"),min(n+1,r-1))]
        def count(i,j,k,l):
            if k<i or l<j: return 0
            return comb(n-j,l-j)*(1 if k else p**(l-j))
    # A_st=(-x)^d, B_st=(-1)^d. Dual kernel=A^{-1}B.
    # Solve ((xA-B)/(x-1))H=A for its top column.
    done = []
    for u,i,j in sorted(types,reverse=True):
        D = r-u
        delta = [0]*(D+1)
        for v,k,l,h in done:
            d = v-u
            if d == 0: continue
            c = (-1)**(d+1)*count(i,j,k,l)
            if c:
                for q,b in enumerate(h):
                    delta[q] += c*b
                    delta[q+d+1] -= c*b
        z = (-1)**(D+1)
        h = []
        for b in delta[:-1]:
            z += b
            h.append(z)
        done.append((u,i,j,h))
    assert u == 0 and h == h[::-1] and min(h)>0
    return tuple(h)

def gamma(h):
    g = []
    d = len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return tuple(g)

def diff(v):
    c = []
    while v:
        c.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return c

def newton(grid):
    return [v for col in zip(*(diff(row) for row in grid)) for v in diff(col)]

def discriminant(g):
    a,b,c,d = g
    return b*b*c*c-4*d*b**3-4*a*c**3-27*(a*d)**2+18*a*b*c*d

assert H("split",4,0,3) == (6,18,6)
assert H("split",1,4,3) == (3,11,3)
for n in range(6,13):
    assert H("split",2,n,n+1) == H("tipped",2,n,n+1)

regions = [("split",p,9-p,0,6) for p in range(1,9)]
regions += [("split",9,0,12,6), ("tipped",2,6,6,6), ("tipless",2,6,6,6)]
vectors, bases = [], []
for kind,p,n,I,J in regions:
    def g(i,j): return gamma(H(kind,p+i,n+j,7))
    gs = [[g(i,j) for j in range(J+1)] for i in range(I+1)]
    bases.append(gs[0][0])
    co = [newton([[v[q] for v in row] for row in gs]) for q in range(4)]
    vectors.extend(v for v in zip(*co) if any(v))
    if kind == "split" and p == 3:
        print("p=3 gamma Newton rows, origin n=6:",co)
    # A proper flag uses at most 12 clique vertices and 6 leaves,
    # or 6 arms with at most 6 independent choices of point labels.
    # Thus the cubic discriminant has bidegree at most (4I,4J).
    dc = newton([[discriminant(g(i,j)) for j in range(4*J+1)]
                 for i in range(4*I+1)])
    print((kind,p,n),"base gamma",bases[-1],"D(base)",dc[0],
          "min Newton(D)",min(dc),"negative entries",sum(z<0 for z in dc),
          "positive entries",sum(z>0 for z in dc),flush=True)

def ev(g,f):
    a,b,c,d = g
    t,q = f.numerator,f.denominator
    return a*q**3+b*t*q*q+c*t*t*q+d*t**3

fs = sorted({Fraction(-i,j) for i in range(1,17) for j in range(1,81)},
            key=lambda f:abs(f.numerator)+f.denominator)
def eligible(f,s):
    return all(s*ev(v,f)>=0 for v in vectors) and all(s*ev(v,f)>0 for v in bases)
pos = [f for f in fs if eligible(f,1)]
neg = [f for f in fs if eligible(f,-1)]
pair = next(((f,t) for f in pos for t in neg if f<t),None)
print("universal rank-seven separators:",pair)
if pair:
    for s,f in zip((1,-1),pair):
        print(f,"signed minima, nonzero Newton vectors and bases:",
              min(s*ev(v,f) for v in vectors),min(s*ev(v,f) for v in bases))

x = sp.Symbol("x")
def sturm(h):
    f = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ).sqf_part()
    seq = [f,f.diff()]
    while seq[-1].degree()>0:
        a,b = seq[-2:]
        c = a.prem(b)
        if b.LC()>0 or (a.degree()-b.degree()+1)%2==0: c = -c
        assert not c.is_zero
        seq.append(c.primitive()[1])
    def variations(z):
        s = [a>0 for a in z if a!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (f.degree(),variations([p.LC()*(-1)**p.degree() for p in seq]),
            variations([p.nth(0) for p in seq]))

totals = {"split":0,"tipped":0,"tipless":0}
repeats = dict.fromkeys(totals,0)
for r in range(8,21):
    cases = [("split",p,r+1-p) for p in range(1,r+2)]
    cases += [(k,m,r-1) for k in ("tipped","tipless") for m in (2,3,4,6,10,32,256)]
    for k,p,n in cases:
        h = H(k,p,n,r)
        d,v,w = sturm(h)
        if v-w != d:
            print("COUNTEREXAMPLE",k,p,n,r,h,"sqf deg, V(-inf), V(0)",d,v,w)
            raise SystemExit
        totals[k] += 1
        repeats[k] += int(d<r-1)
        if r==12 and (k,p) in {("split",3),("tipless",32),("tipped",32)}:
            print("natural rank 12",k,p,n,"gamma",gamma(h),"Sturm",d,v,w)
print("natural-rank checks passed:",totals,"with repeated roots:",repeats)
```
