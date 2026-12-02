```python
from itertools import product
from math import comb, prod
from fractions import Fraction
from functools import lru_cache
import numpy as np

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@lru_cache(None)
def branch(h, lengths, grouped):
    if grouped:
        s, q = lengths
        proper = [(i,j) for i in range(h) for j in range(h)
                  if i+2*j < h and i+j <= s]
        rank = lambda a: a[0]+2*a[1]
        def below(a,b):
            i,j = a
            u,v = (0,s) if b is None else b
            return C(v,j)*sum(C(v-j,l)*q**l*C(u,i-l) for l in range(i+1))
    else:
        proper = [a for a in product(range(3), repeat=len(lengths)) if sum(a)<h]
        rank = sum
        def below(a,b):
            b = (2,)*len(a) if b is None else b
            if any(i>j for i,j in zip(a,b)):
                return 0
            return prod(n for i,j,n in zip(a,b,lengths) if (i,j)==(1,2))
    states = proper+[None]
    ranks = [rank(a) for a in proper]+[h]
    Z = [[(int(b is None) if a is None else below(a,b)) for a in states]
         for b in states]
    return ranks,Z

def gamma(R,A,B):
    ra,za = A
    rb,zb = B
    flats = sorted((i+j,a,b) for a,i in enumerate(ra) for b,j in enumerate(rb)
                   if i+j<R)
    flats.append((R,len(ra)-1,len(rb)-1))
    F = []
    for r,a,b in flats:
        if not r:
            F.append([1])
            continue
        sums = [[0]*(r-d+1) for d in range(r+1)]
        for (u,c,e),f in zip(flats,F):
            m = za[a][c]*zb[b][e]
            if m:
                d = r-u
                assert d>0
                for j,v in enumerate(f):
                    sums[d][j] += m*v
        f = [0]*(r+1)
        for d in range(1,r+1):
            sign = (-1)**(d+1)
            for j,v in enumerate(sums[d]):
                for k in range(d+1):
                    f[j+k] += sign*v
        F.append(f)
    # Props. 4.6 and 4.7: F*(F*)^{-1}=1 and H*=F*(zeta^rev)^sgn.
    H = f.copy()
    for d in range(1,R+1):
        for j,v in enumerate(sums[d]):
            H[j+d] += (-1)**d*v
    assert H.pop()==0 and H==H[::-1]
    g = []
    for i in range((R-1)//2+1):
        g.append(H[i]-sum(v*C(R-1-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

def g6(s,t,q,p):
    return gamma(6,branch(3,(s,q),True),branch(4,(t,p),True))

def g7(*ns):
    return gamma(7,branch(3,ns[:2],False),branch(5,ns[2:],False))

def newton(grid,degs):
    a = grid.copy()
    for axis,n in enumerate(degs):
        b = a.swapaxes(0,axis)
        for j in range(1,n+1):
            b[j:] = b[j:]-b[j-1:-1]
    return a

def extend(a,degs,power):
    for axis,d in enumerate(degs):
        T = np.array([[C(i,j) for j in range(d+1)] for i in range(power*d+1)],
                     dtype=object)
        a = np.moveaxis(np.tensordot(T,a,axes=(1,axis)),0,axis)
    return a

def disc(g):
    if len(g)==3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def run(R,func,origin,degs,power):
    shape = tuple(d+1 for d in degs)
    k = (R-1)//2+1
    grid = np.empty(shape+(k,),dtype=object)
    for idx in np.ndindex(shape):
        grid[idx] = func(*(a+i for a,i in zip(origin,idx)))
    co = newton(grid,degs)
    base = tuple(grid[(0,)*len(degs)])
    print("rank",R,"origin",origin,"G increasing-order",base,"disc",disc(base))
    print("gamma Newton coefficient ranges",[(min(x.flat),max(x.flat))
          for x in np.moveaxis(co,-1,0)])
    # A common rational separator is also an independent sign certificate.
    rows = [tuple(row) for row in co.reshape(-1,k) if any(row)]
    common = {}
    for z in sorted({Fraction(-p,q) for p in range(1,41) for q in range(1,101)}):
        p,q = z.numerator,z.denominator
        vals = [sum(v*p**j*q**(k-1-j) for j,v in enumerate(row)) for row in rows]
        sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if sign and (sign not in common or max(abs(p),q)<common[sign][0]):
            common[sign]=(max(abs(p),q),str(z),min(vals),max(vals))
    print("simple common separators",common)
    dense = extend(co,degs,power)
    D = disc(tuple(np.moveaxis(dense,-1,0)))
    dc = newton(D,tuple(power*d for d in degs))
    print("discriminant Newton certificate: shape",dc.shape,"negative",sum(v<0 for v in dc.flat),
          "zero",sum(v==0 for v in dc.flat),"min",dc.min(),"max",dc.max(),
          "constant",dc[(0,)*len(degs)])
    if D.min()<0:
        i=np.unravel_index(D.argmin(),D.shape)
        print("COUNTEREXAMPLE",tuple(a+j for a,j in zip(origin,i)),tuple(dense[i]),D[i])
    return co

co6 = run(6,g6,(2,2,3,3),(2,3,2,3),2)
co7 = run(7,g7,(3,)*5,(1,)*5,4)
```
