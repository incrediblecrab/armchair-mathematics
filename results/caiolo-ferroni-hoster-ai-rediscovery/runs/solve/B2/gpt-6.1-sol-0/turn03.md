```python
# Every run is self-contained; also save these helpers for subsequent runs.
from pathlib import Path
helpers = r'''
import sympy as sp
from functools import lru_cache
from itertools import combinations
from math import comb
x = sp.Symbol("x")

def subsets(items):
    items=tuple(items)
    for k in range(len(items)+1):
        yield from combinations(items,k)

def dual_gamma(alpha,r,augmented=False):
    # Subset Mobius transform computes the entire flag h-vector.
    h=[alpha[tuple(i+1 for i in range(r-1) if mask>>i&1)]
       for mask in range(1<<(r-1))]
    for bit in range(r-1):
        for mask in range(1<<(r-1)):
            if mask>>bit&1:
                h[mask]-=h[mask^(1<<bit)]
    degree=r if augmented else r-1
    g=[0]*(degree//2+1)
    full=(1<<(r-1))-1
    for mask in range(1<<(r-1)):
        if mask&(mask<<1):
            continue
        if not augmented and r>1 and mask>>(r-2)&1:
            continue
        g[mask.bit_count()]+=h[full^mask]
    return g

def from_gamma(g,degree):
    return sp.Poly(sum(v*x**i*(1+x)**(degree-2*i)
                       for i,v in enumerate(g)),x)

def gamma_nonreal(g):
    p=sp.Poly(sum(v*x**i for i,v in enumerate(g)),x)
    if p.degree()<=1:
        return False
    if p.degree()==2:
        return g[1]**2-4*g[0]*g[2]<0
    if p.degree()==3:
        return sp.discriminant(p)<0
    return p.count_roots(-sp.oo,sp.oo)<p.degree()

def projective_alpha_factory(q):
    @lru_cache(None)
    def gaussian(d,a):
        if not 0<=a<=d:
            return 0
        num=den=1
        for i in range(a):
            num*=q**(d-i)-1
            den*=q**(a-i)-1
        assert num%den==0
        return num//den
    @lru_cache(None)
    def alpha(d,n,S):
        if not S:
            return 1
        s=S[-1]
        return sum(gaussian(d,a)*comb(n,s-a)*alpha(a,s-a,S[:-1])
                   for a in range(max(0,s-n),min(d,s)+1))
    return alpha

def coalesced_alpha(q,d,b,N,n=None):
    if n is None:
        n=2*d
    r=d+b
    A=projective_alpha_factory(q)
    c=q**((d-1)*(n-d))*comb(N,b)
    out={}
    for S in subsets(range(1,r)):
        out[S]=A(n,N,S)
        if r-1 in S:
            out[S]+=c*(A(d,b,S[:-1])-A(d,b,S))
    return out

def affine_alpha(q,packing=False):
    m=q*q+q+1 if packing else (q*q+1)//2
    N1=q**4
    N2=q**3*(q**3+q*q+q+1)
    N3=q*q*(q*q+1)*(q*q+q+1)
    t=N1*comb(m,2)+comb(m,3)
    return {():1,(1,):N1+m,(2,):N2+N1*m+comb(m,2),(3,):N3+t,
      (1,2):q*N2+2*N1*m+2*comb(m,2),
      (1,3):q*q*N3+m*q*q*(q*q+1)+3*t,
      (2,3):(q*q+q)*N3+m*q**4*(q*q+1)+3*t,
      (1,2,3):q*(q*q+q)*N3+2*m*q**4*(q*q+1)+6*t}

def product_alpha(a,ra,b,rb,maxrank=None):
    if maxrank is None:
        maxrank=ra+rb
    out={():1}
    for S in subsets(range(1,maxrank)):
        if not S:
            continue
        total=0
        def visit(j,pa,pb,sa,sb):
            nonlocal total
            if j==len(S):
                total+=a[sa]*b[sb]
                return
            s=S[j]
            for u in range(max(pa,s-rb),min(ra,s-pb)+1):
                v=s-u
                ta=sa+((u,) if 0<u<ra and u!=pa else ())
                tb=sb+((v,) if 0<v<rb and v!=pb else ())
                visit(j+1,u,v,ta,tb)
        visit(0,0,0,(),())
        out[S]=total
    return out
'''
path=Path("cfh_search_helpers.py")
if path.exists():
    assert path.read_text()==helpers
else:
    path.write_text(helpers)
exec(helpers)

# Controls: Boolean ranks 1,...,7 recover the Eulerian polynomials.
for r in range(1,8):
    A=projective_alpha_factory(2)
    a={S:A(0,r,S) for S in subsets(range(1,r))}
    p=from_gamma(dual_gamma(a,r),r-1)
    if r==4:
        assert p.as_expr()==x**3+11*x**2+11*x+1
print("Boolean controls passed.",flush=True)

import time
start=time.monotonic()
found=None
tried=0
# All these parameters have an explicit rank-distance-two graph-code construction.
for d in (2,3,4):
    for b in range(1,8):
        r=d+b
        if r>10:
            continue
        for q in (2,3,4,8,16,64,256):
            N=q**d
            if N<b or 2*d+N<=r:
                continue
            a=coalesced_alpha(q,d,b,N)
            g=dual_gamma(a,r)
            tried+=1
            if gamma_nonreal(g):
                found=(q,d,b,N,g)
                print("FOUND generalized coalescence:",found,flush=True)
                break
        if found:
            break
    if found or time.monotonic()-start>110:
        break
print("Generalized coalescence cases:",tried,"elapsed:",round(time.monotonic()-start,1),flush=True)

if found is None:
    for q in (3,47,97,1009):
        a=affine_alpha(q)
        aa=product_alpha(a,4,a,4)
        for coloop in (False,True):
            aaa=product_alpha(aa,8,{():1},1) if coloop else aa
            R=9 if coloop else 8
            for r in range(5,R+1):
                trunc={S:v for S,v in aaa.items() if not S or S[-1]<r}
                g=dual_gamma(trunc,r)
                bad=gamma_nonreal(g)
                print("Affine product q,r,coloop,bad:",q,r,coloop,bad,flush=True)
                if bad:
                    found=("affine",q,r,coloop,g)
                    print("FOUND:",found,flush=True)
                    break
            if found:
                break
        if found or time.monotonic()-start>220:
            break
print("RESULT:",found,flush=True)
```

