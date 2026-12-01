```python
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R,q,u = ring("q,u", ZZ)
@cache
def G(n,k,v):
    if k==0 or k==n:
        return R.one
    return G(n-1,k-1,v) + (q,u)[v]**k * G(n-1,k,v)

def gamma(T,r,deleted):
    # Rank-selected flag counts for each flat type; empty flag counted once.
    @cache
    def flags(T,r):
        S,I,J = T
        f = [R.zero for _ in range(1<<(r-1))]
        f[0] = R.one
        for s,i,j in product(range(S+1),range(I+1),range(J+1)):
            k = s+i+j
            if not 0<k<r or (deleted and (s,i,j)==(1,0,0)):
                continue
            n = G(S,s,0)*G(I,i,0)*G(J,j,1)*q**((S-s)*i)*u**((S-s)*j)
            bit = 1<<(k-1)
            for mask,a in enumerate(flags((s,i,j),k)):
                f[bit|mask] += n*a
        return f
    h = flags(T,r)[:]
    for i in range(r-1):
        for m in range(1<<(r-1)):
            if m & (1<<i):
                h[m] -= h[m^(1<<i)]
    g = [R.zero for _ in range((r-1)//2+1)]
    for s in range(1<<(r-2)):
        if not (s & (s<<1)):
            g[s.bit_count()] += h[(1<<(r-1))-1-s]
    return g

def disc(g):
    if len(g)==3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def shifted(p):
    # Coefficients in (q-2,u-2); separate binomial transforms.
    a,b = {},{}
    for (i,j),v in p.items():
        for k in range(i+1):
            a[k,j] = a.get((k,j),0) + v*comb(i,k)*2**(i-k)
    for (k,j),v in a.items():
        for l in range(j+1):
            b[k,l] = b.get((k,l),0) + v*comb(j,l)*2**(j-l)
    return {k:v for k,v in b.items() if v}

for T,deleted,label in [((1,2,4),False,"retained PG(2,q),PG(4,u)"),
                        ((1,3,3),True,"point-deleted PG(3,q),PG(3,u)")]:
    for r in (6,7):
        g = gamma(T,r,deleted)
        D = disc(g)
        B = shifted(D)
        neg = [(k,int(v)) for k,v in B.items() if v<0]
        print(label,"rank",r,"gamma at (2,2)",[int(shifted(p)[0,0]) for p in g])
        print("gamma_0(q,u) =",g[0])
        print("discriminant: bidegree",tuple(max(k[i] for k in B) for i in (0,1)),
              "nonzero coefficients",len(B),"negative",len(neg),
              "min nonzero",min(B.values()),"constant",B[0,0],
              "unshifted negative",sum(v<0 for v in D.values()),flush=True)
        if neg:
            print("negative coefficient examples",neg[:3])
```
