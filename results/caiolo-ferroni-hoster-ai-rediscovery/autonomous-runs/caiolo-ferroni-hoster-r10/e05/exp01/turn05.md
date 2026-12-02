```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
import sympy as sp

def gamma(h):
    m = len(h)-1
    assert h == h[::-1]
    g = []
    for k in range(m//2+1):
        g.append(h[k]-sum(c*comb(m-2*j,k-j) for j,c in enumerate(g)))
    return tuple(g)

def mask(indices):
    return sum(1 << i for i in indices)

def direct(n, lines):
    E = (1 << n)-1
    assert all((L & K).bit_count() <= 1
               for i,L in enumerate(lines) for K in lines[:i])
    def primal(S):
        k = S.bit_count()
        return min(k,2) if k <= 2 or any(S & L == S for L in lines) else 3
    rk = [S.bit_count()-3+primal(E^S) for S in range(E+1)]
    flats = [S for S in range(E+1) if all(
        rk[S | (1 << i)] > rk[S] for i in range(n) if not S & (1 << i))]
    flatset = set(flats)
    upper = {}
    for F in flats:
        free = E ^ F
        U = free
        ts = []
        while True:
            if (F | U) in flatset:
                ts.append(F | U)
            if not U:
                break
            U = (U-1) & free
        upper[F] = ts[::-1]
    print("labeled flat lattice built:", n, len(flats), flush=True)
    H = {E:(1,)}
    for F in reversed(flats[:-1]):
        ts = upper[F]
        rev = {T:[0]*(rk[T]-rk[F]+1) for T in ts}
        for U in ts:
            mu = 1 if U == F else -sum(rev[U])
            u = rk[U]-rk[F]
            for T in upper[U]:
                rev[T][u] += mu
        h = [0]*(rk[E]-rk[F])
        for T in ts[1:]:
            p = rev[T]
            assert sum(p) == 0
            sign = (-1)**(rk[T]-rk[F])
            q = 0
            for i,c in enumerate(p[:-1]):
                q -= sign*c
                for j,v in enumerate(H[T]):
                    h[i+j] += q*v
        H[F] = tuple(h)
    h = H[flats[0]]
    return sorted(Counter(rk[F] for F in flats).items()), h, gamma(h)

vec = [v for v in product(range(3),repeat=3) if any(v) and next(c for c in v if c)==1]
pts = [v for v in vec if v != (1,0,0)]
plane = [mask(i for i,v in enumerate(pts) if sum(a*b for a,b in zip(v,w))%3 == 0)
         for w in vec]
assert Counter(L.bit_count() for L in plane) == {3:4, 4:9}

P0 = (165,63722,1239001,3127382,631621)
delta = {3:(-1,-494,-11616,-34304,-7936),
         4:(-4,-1955,-44367,-125258,-27589),
         10:(-120,-45304,-866207,-2155289,-429682)}
t = sp.symbols("t")
for name,lines in [("PG(2,3) minus (1:0:0)",plane),
                   ("10-line plus incident 3-line",[mask(range(10)),mask((0,10,11))])]:
    counts,h,g = direct(12,lines)
    assert g == tuple(c+sum(delta[L.bit_count()][j] for L in lines) for j,c in enumerate(P0))
    f = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    sq = f.sqf_part()
    st = sq.sturm()
    signs = [[int(sp.sign(z)) for z in col] for col in
             ([p.LC()*(-1)**p.degree() for p in st],
              [p.eval(0) for p in st], [p.LC() for p in st])]
    def variations(s):
        s = [i for i in s if i]
        return sum(a != b for a,b in zip(s,s[1:]))
    print(name, "flats by rank", counts, "H* ascending", h, "Gamma ascending", g,
          "square-free degree",sq.degree(),"Sturm variations",list(map(variations,signs)),flush=True)

@cache
def rank(a,b):
    return min(3,min(2,a)+b)

@cache
def H(a,b):
    k = rank(a,b)
    if a and rank(a-1,b) < k:
        return H(a-1,b)
    if b and rank(a,b-1) < k:
        return H(a,b-1)
    if not a+b:
        return (1,)
    r = a+b-k
    h = [0]*(r+1)
    for i in range(a+1):
        for j in range(b+1):
            k1 = rank(i,j)
            if (i,j)==(a,b) or (i and rank(i-1,j)<k1) or (j and rank(i,j-1)<k1):
                continue
            u = r-i-j+k1
            c = (-1)**(u+1)*comb(a,i)*comb(b,j)
            for e,v in enumerate(H(i,j)):
                for z in range(e,e+u+1):
                    h[z] += c*v
    h[-1] += (-1)**r
    assert h.pop() == 0
    return tuple(h)

for n in range(4,12):
    b = lambda s: comb(s,2)
    P = {s:gamma(H(s,n-s)) for s in range(2,n)}
    d = len(P[2])-1
    R = [tuple(b(s)*a + (b(n)-b(m))*(c-v) for a,c,v in zip(P[m],P[s],P[2]))
         for m in P for s in range(2,min(m,n-m+1)+1)]
    assert min(min(q[0],q[-1]) for q in R) > 0
    pts = [Fraction(0)]
    if d > 1:
        for e in range(-32,16):
            for k in range(8,16):
                x = -Fraction(k,8)*Fraction(2)**e
                if all((-1)**len(pts)*sum(c*x**i for i,c in enumerate(q))>0 for q in R):
                    pts.append(x)
                    if len(pts) == d:
                        break
            if len(pts) == d:
                break
        assert len(pts) == d
    print("small n",n,"degree",d,"conditioned corners",len(R),"test points",list(map(str,pts)),flush=True)
```
