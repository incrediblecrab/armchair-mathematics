```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def lin(terms, length):
    out = [0] * length
    for a, v in terms:
        for i, z in enumerate(v):
            out[i] += a*z
    return tuple(out)

def mul(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return tuple(out)

def Q(d):
    return ((-1)**d,) * (d+1)

def W(d):
    # Z_d-Q_d, after eliminating the top entry of the bottom row of Q^{-1}.
    return ((-1)**(d+1),) * d

@lru_cache(None)
def boolean(j):
    if not j:
        return (1,)
    return lin(((-C(j,i), mul(boolean(i), Q(j-i))) for i in range(j)), j+1)

@lru_cache(None)
def circuit(b, k):
    # Bottom-to-top Q^{-1} for U_{b-1,b} plus k coloops.
    s = b-1+k
    terms = [(-C(b,i)*C(k,j), mul(boolean(i+j), Q(s-i-j)))
             for i in range(b-1) for j in range(k+1)]
    terms += [(-C(k,j), mul(circuit(b,j), Q(k-j))) for j in range(k)]
    return lin(terms, s+1)

def gamma(h):
    p = list(h)
    s = len(p)-1
    g = []
    for i in range(s//2+1):
        a = p[i]
        g.append(a)
        for j in range(s-2*i+1):
            p[i+j] -= a*C(s-2*i,j)
    assert not any(p)
    return tuple(g)

@lru_cache(None)
def basis(r):
    U = [gamma(mul(boolean(j), W(r-j))) for j in range(r)]
    D = {}
    for b in range(3,r+1):
        D[b] = []
        for k in range(r-b+1):
            d = r-b+1-k
            terms = [(1, mul(circuit(b,k), W(d))),
                     (-b, mul(boolean(b-1+k), W(d)))]
            if d > 1:
                terms.append((-1, mul(boolean(b+k), W(d-1))))
            D[b].append(gamma(lin(terms,r)))
    return U,D

@lru_cache(None)
def profiles(r,n):
    U,D = basis(r)
    L = (r-1)//2+1
    return (lin(((C(n,j),v) for j,v in enumerate(U)), L),
            {b:lin(((C(n-b,k),v) for k,v in enumerate(row)), L)
             for b,row in D.items()})

def direct(r,n,blocks):
    E = (1<<n)-1
    assert all((a|b).bit_count() >= r+2
               for i,a in enumerate(blocks) for b in blocks[:i])
    rank = [min(X.bit_count(),r) -
            int(X.bit_count() <= r and any(X&B == B for B in blocks))
            for X in range(E+1)]
    flats = [X for X in range(E+1)
             if all(rank[X|1<<j] > rank[X] for j in range(n) if not X>>j&1)]
    h = {E:(1,)}
    for X in sorted((X for X in flats if X != E), key=rank.__getitem__, reverse=True):
        d = r-rank[X]
        terms = [(1, (0,)*d+((-1)**d,))]
        terms += [(-1, mul(Q(rank[Y]-rank[X]),p))
                  for Y,p in h.items() if X&Y == X]
        v = lin(terms,d+1)
        assert v[-1] == 0
        h[X] = v[:-1]
    return len(flats),h[0]

r,n = 7,9
blocks = [0b000000111,0b111111000]
nf,h = direct(r,n,blocks)
u,ds = profiles(r,n)
g = lin([(1,u)]+[(1,ds[B.bit_count()]) for B in blocks], len(u))
assert gamma(h) == g
x = sp.symbols("x")
p = sp.Poly.from_list(list(reversed(h)),x)
print("independent mixed check: r,n,block masks,flats =",r,n,blocks,nf)
print("U, D3, D6, G, H (ascending) =", u,ds[3],ds[6],g,h)
print("gcd degree, distinct roots in (-inf,0), constant =",
      p.gcd(p.diff()).degree(),p.count_roots(-sp.oo,0),p.eval(0))

def vertex(r,n,b,mode):
    u,D = profiles(r,n)
    if not b:
        return u
    if mode == "near":
        # A given (r-1)-set misses at most one element of at most one block.
        den = b*C(n-b,r-b)+C(n-b,r-b-1)
        num = C(n,r-1)
    else:
        den,num = C(r+1,b),C(n,b)
    return lin([(den,u),(num,D[b])],len(u))

def differences(r,start,b,mode):
    # Polynomial in n, expressed exactly in binom(n-start,k).
    deg = r-1 if not b else (2*r-b-1 if mode == "near" else r)
    rows = [vertex(r,start+i,b,mode) for i in range(deg+2)]
    out = []
    for k in range(deg+1):
        out.append(rows[0])
        rows = [tuple(y-x for x,y in zip(a,z)) for a,z in zip(rows,rows[1:])]
    assert not any(rows[0])
    return out

grid = sorted({Fraction(p,q) for p in range(1,13) for q in range(1,201)}
              | {Fraction(1,2**j) for j in range(8,21)})

def ev(v,a):
    # denominator^degree times v(-a)
    m,n = a.numerator,a.denominator
    y = 0
    for i,c in enumerate(v):
        y += c*(-m)**i*n**(len(v)-1-i)
    return y

def certificate(r,start,mode):
    labels = [(b,k,v) for b in [0,*range(3,r+1)]
              for k,v in enumerate(differences(r,start,b,mode)) if any(v)]
    d = (r-1)//2
    for idx in [0,d]:
        bad = [(b,k,v[idx]) for b,k,v in labels if v[idx]<0 or (k==0 and v[idx]==0)]
        if bad:
            return False,("endpoint",idx,bad[:4])
    last = Fraction(0)
    seps = []
    for j in range(1,d):
        good = []
        for a in grid:
            if a <= last:
                continue
            if all(((-1)**j*ev(v,a) > 0 if k==0 else (-1)**j*ev(v,a) >= 0)
                   for b,k,v in labels):
                good.append(a)
            elif good:
                break
        if not good:
            return False,("no separator",j,tuple(seps))
        last = min(good,key=lambda a:(a.numerator+a.denominator,a.denominator))
        seps.append(last)
    coords = [(v[0],*(int((-1)**j)*ev(v,a) for j,a in enumerate(seps,1)),v[-1])
              for b,k,v in labels]
    base = [z for z,(_,k,_) in zip(coords,labels) if k==0]
    return True,("separators -a",tuple(map(str,seps)),
                 "coefficient vectors",len(labels),
                 "Newton minima",tuple(map(min,zip(*coords))),
                 "base minima",tuple(map(min,zip(*base))))

for r in range(7,11):
    for start in (r+1,r+2,r+4,2*r,4*r):
        ok,result = certificate(r,start,"near")
        print("all n >=",start,"r =",r,"near simplex:",result,flush=True)
        if ok:
            break
    if start != r+1:
        for n in range(r+1,start):
            groups = [[vertex(r,n,b,mode) for b in [0,*range(3,r+1)]]
                      for mode in ("upper","near")]
            summary = [(min(v[0] for v in group),min(v[-1] for v in group))
                       for group in groups]
            print("finite residual r,n; (constant,lead) minima, upper/near:",
                  r,n,summary)
```
