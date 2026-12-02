```python
from itertools import product
from math import comb, factorial, prod, gcd
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.polys.rings import ring

def leaf(c, n):
    return np.arange(c+1), np.array([
        [0 if j<i else 1 if j==c else comb(n-i,j-i) for j in range(c+1)]
        for i in range(c+1)], dtype=object)

def trunc_sum(A, B, h):
    r, Z = A
    s, W = B
    ranks = (r[:, None]+s).ravel()
    take = np.flatnonzero(ranks<h)
    K = np.kron(Z, W)
    L = np.zeros((len(take)+1, len(take)+1), dtype=object)
    L[:-1,:-1] = K[np.ix_(take,take)]
    L[:,-1] = 1
    return np.append(ranks[take],h), L

def gamma(P):
    ranks, Z = P
    h = int(max(ranks))
    ix = [np.flatnonzero(ranks==j) for j in range(h)]
    blocks = {(i,j): Z[np.ix_(ix[i],ix[j])] for j in range(1,h) for i in range(j)}
    vec = {0: np.array([1], dtype=object)}
    f = [1]
    for mask in range(1,1<<(h-1)):
        j = mask.bit_length()
        prev = mask ^ (1<<(j-1))
        v = vec[prev] @ blocks[prev.bit_length(),j]
        vec[mask] = v
        f.append(int(sum(v)))
    for i in range(h-1):
        for mask in range(1<<(h-1)):
            if (mask>>i)&1:
                f[mask] -= f[mask^(1<<i)]
    g = [0]*((h-1)//2+1)
    for S in range(1<<(h-2)):
        if not (S & (S<<1)):
            g[S.bit_count()] += f[((1<<(h-1))-1)^S]
    return tuple(g)

def two(m,n):
    return gamma(trunc_sum(leaf(3,m),leaf(5,n),7))

def four(a,b,c,d):
    L = trunc_sum(leaf(3,a),leaf(2,b),4)
    R = trunc_sum(leaf(3,c),leaf(3,d),5)
    return gamma(trunc_sum(L,R,7))

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def interpolate(fun, base, degs):
    R,*X = ring(",".join("x"+str(i) for i in range(len(base))),sp.ZZ)
    grid = list(product(*(range(d+1) for d in degs)))
    v = {p:fun(*(a+b for a,b in zip(base,p))) for p in grid}
    for i,di in enumerate(degs):
        for step in range(1,di+1):
            for p in reversed(grid):
                if p[i]>=step:
                    q = p[:i]+(p[i]-1,)+p[i+1:]
                    v[p] = tuple(a-b for a,b in zip(v[p],v[q]))
    scale = prod(factorial(d) for d in degs)
    G = [R.zero for _ in range(4)]
    for p in grid:
        w = R.one * (scale//prod(factorial(j) for j in p))
        for x,j in zip(X,p):
            for k in range(j):
                w *= x-k
        G = [g+w*n for g,n in zip(G,v[p])]
    return G,scale

def ev(P,pt):
    return sum(int(v)*prod(x**j for x,j in zip(pt,e)) for e,v in P.items())

def sign_certificate(G):
    qs = sorted({Fraction(-p,q) for p in range(1,33) for q in range(1,33)},
                key=lambda f:(f.denominator+abs(f.numerator),f.denominator))
    picks = {}
    for q in qs:
        p,s = q.numerator,q.denominator
        C = sum((g*(p**i*s**(3-i)) for i,g in enumerate(G)), G[0].ring.zero)
        a,b = min(C.values()),max(C.values())
        if a>0 and ev(C,(0,)*(len(next(iter(C)))))>0:
            picks.setdefault(1,(q,int(a),int(b)))
        if b<0 and ev(C,(0,)*(len(next(iter(C)))))<0:
            picks.setdefault(-1,(q,int(a),int(b)))
        if len(picks)==2 and picks[1][0]<picks[-1][0]:
            return picks
    return picks

assert gamma(leaf(3,4)) == (3,5)
for name,fun,base,degs in [
    ("two",two,(4,6),(2,4)), ("four",four,(3,2,3,3),(2,1,2,2))]:
    G,D = interpolate(fun,base,degs)
    pt = tuple(5+i for i in range(len(base)))
    assert tuple(ev(g,pt) for g in G)==tuple(D*v for v in fun(*(a+b for a,b in zip(base,pt))))
    g0 = fun(*base)
    delta = disc(G)
    vals = list(map(int,delta.values()))
    print(name,"base",base,"gamma",g0,"discriminant",disc(g0),
          "interpolation scale",D,flush=True)
    print("scaled discriminant: multidegree",tuple(max(e[i] for e in delta) for i in range(len(base))),
          "terms",len(vals),"min",min(vals),"negative",sum(v<0 for v in vals),
          "constant",ev(delta,(0,)*len(base)),flush=True)
    print("common sign separators (q,min,max of scaled coefficients)",sign_certificate(G),flush=True)
    if name=="two":
        R,s = ring("s",sp.ZZ)
        # t=1+s, so m-4=s^2+2s and n-6=1+2s.
        sl = sum((R.one*int(v)*(s*s+2*s)**i*(1+2*s)**j
                  for (i,j),v in delta.items()),R.zero)
        print("balanced scaled discriminant in t-1: degree",sl.degree(),
              "min coefficient",min(sl.values()),"constant",ev(sl,(0,)),
              "leading",sl.LC,flush=True)
```
