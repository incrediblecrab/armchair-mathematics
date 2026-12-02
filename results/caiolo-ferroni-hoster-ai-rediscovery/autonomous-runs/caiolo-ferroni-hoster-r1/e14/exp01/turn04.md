```python
from itertools import product
from collections import defaultdict, Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, prod
import sympy as sp

# Turn the common root separators into a quantitative, profile-independent
# bound on each normalized Newton ratio. The root in (a/b,c/d) gives a
# factor t+r that is a positive combination of bt+a and dt+c; 1/0 is infinity.
ends=((0,1),(1,1024),(1,60),(1,12),(2,7),(15,13),(1,0))
def box_bounds(intervals):
    corners=[]
    for mask in range(64):
        p=[1]
        key=0
        for i,E in enumerate(intervals):
            bit=(mask>>i)&1
            key+=bit*3**i
            a,b=E[bit]
            p=[a*x+b*y for x,y in zip(p+[0],[0]+p)]
        corners.append((key,p))
    # No ternary carries. Each group is one monomial in the twelve
    # nonnegative mixing weights of the six linear factors.
    N=[[0]*729 for _ in range(5)]
    D=[[0]*729 for _ in range(5)]
    for k,p in corners:
        for l,q in corners:
            h=k+l
            for j in range(1,6):
                N[j-1][h]+=p[j]*q[j]
                D[j-1][h]+=p[j-1]*q[j+1]
    return tuple(min(Fraction(n*comb(6,j-1)*comb(6,j+1),d*comb(6,j)**2)
                     for n,d in zip(N[j-1],D[j-1]) if d) for j in range(1,6))
intervals=list(zip(ends,ends[1:]))
bounds=box_bounds(intervals)
if min(bounds)<=1:
    half=[]
    for (a,b),(c,d) in intervals:
        if a==0: mid=(c,2*d)
        elif d==0: mid=(2*a,b)
        else: mid=(a*d+b*c,2*b*d)
        half.append((((a,b),mid),(mid,(c,d))))
    bounds=tuple(map(min,zip(*(box_bounds(box) for box in product(*half)))))
print("Certified lower bounds from separators alone, normalized Newton indices 1..5:",
      [str(v) for v in bounds],flush=True)

# Independent computation on the closest finite ray from the 110-ray
# scan: no whole-mask restriction recursion, gamma packing, or interpolation.
# Construct flats by R(v+e_i)>R(v) for every non-full block; then solve
# A H*=Z(-x) on the resulting containment orbits in the ordinary x basis.
f=(0,5,6,10,5,9,10,14,5,9,10,14,10,13,14,14)
s=tuple(f[1<<b] for b in range(4))
outside=[tuple(i for i in range(4) if not J>>i&1) for J in range(16)]
def direct(n):
    @lru_cache(None)
    def rank(v):
        return min(cap+sum(v[i] for i in ix) for cap,ix in zip(f,outside))
    flats=[]
    for v in product(*(tuple(range(k))+(a,) for k,a in zip(s,n))):
        k=rank(v)
        if all(v[i]==n[i] or rank(v[:i]+(v[i]+1,)+v[i+1:])>k for i in range(4)):
            flats.append((k,v))
    flats.sort(reverse=True)
    assert flats[0]==(14,n) and flats[-1]==(0,(0,0,0,0))
    upper=[]
    @lru_cache(None)
    def ext(i,a,b):
        return 1 if b==n[i] else comb(n[i]-a,b-a)
    for k,v in flats:
        hmax=14-k
        a=[0]*hmax+[(-1)**hmax]
        for l,w,products in upper:
            if l<=k or any(b<c for b,c in zip(w,v)): continue
            h=l-k
            count=prod(ext(i,v[i],w[i]) for i in range(4))
            scale=count if h%2 else -count
            for j,val in enumerate(products[h]):
                a[j]+=scale*val
        if hmax:
            assert a.pop()==0 and a==a[::-1]
        multiples=[None]
        for h in range(1,k+1):
            multiples.append(tuple(sum(a[max(0,j-h):j+1]) for j in range(len(a)+h)))
        upper.append((k,v,multiples))
    H=tuple(a)
    g=[]
    for j in range(7):
        g.append(H[j]-sum(g[i]*comb(13-2*i,j-i) for i in range(j)))
    assert all(H[k]==sum(g[i]*comb(13-2*i,k-i) for i in range(7) if i<=k<=13-i)
               for k in range(14))
    return H,tuple(g),len(flats)

# Negating the primitive pseudo-remainder gives an ordinary Sturm chain
# up to positive scalings when the divisor is given positive leading term.
def sturm(coeff):
    x=sp.Symbol("x")
    p=sp.Poly.from_list(coeff[::-1],x,domain=sp.ZZ)
    out=[]
    for q,m in p.sqf_list()[1]:
        chain=[q,q.diff()]
        while chain[-1].degree()>0:
            b=chain[-1]
            z=chain[-2].prem(b if b.LC()>0 else -b)
            assert not z.is_zero
            chain.append(-z.primitive()[1])
        def changes(seq):
            signs=[a>0 for a in seq if a]
            return sum(int(bool(a)!=bool(b)) for a,b in zip(signs,signs[1:]))
        out.append((q.degree(),m,changes([(-1)**b.degree()*b.LC() for b in chain]),
                    changes([b.TC() for b in chain])))
    return out

for u in (2,100000):
    n=(s[0],s[1],s[2]+u,s[3]+u*u)
    H,g,count=direct(n)
    print("u",u,"sizes",n,"flat orbits",count,"gamma" if u==2 else "gamma constant",
          g if u==2 else g[0],"G square-free Sturm",sturm(g),
          "H* square-free Sturm",sturm(H),flush=True)
```
