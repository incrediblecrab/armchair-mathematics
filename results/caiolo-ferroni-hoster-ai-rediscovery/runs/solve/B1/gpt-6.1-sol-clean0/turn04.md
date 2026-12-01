```python
# Each run starts a fresh interpreter. Save reusable definitions explicitly.
source = r'''
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
import sympy as sp
x = sp.Symbol("x")

def affine_flags(q,m):
    n1=q**4
    n2=q**3*(q**3+q**2+q+1)
    n3=q**2*(q**2+1)*(q**2+q+1)
    a=[1, n1+m, n2+n1*m+comb(m,2), 0,
       n3+n1*comb(m,2)+comb(m,3), 0, 0, 0]
    a[3]=q*n2+2*n1*m+2*comb(m,2)
    a[5]=q*q*n3+m*q*q*(q*q+1)+3*n1*comb(m,2)+3*comb(m,3)
    a[6]=(q*q+q)*n3+m*q**4*(q*q+1)+3*n1*comb(m,2)+3*comb(m,3)
    a[7]=q*(q*q+q)*n3+2*m*q**4*(q*q+1)+6*n1*comb(m,2)+6*comb(m,3)
    return a

@lru_cache(None)
def weak_ranks(r,k):
    return tuple(combinations_with_replacement(range(r+1),k))

def flag_weight(a,seq,r):
    mask=0
    for s in seq:
        if 0<s<r: mask |= 1<<(s-1)
    return a[mask]

def product_flags_two(a,b,R,coloop=False):
    ra=(len(a)-1).bit_length()+1
    rb=(len(b)-1).bit_length()+1
    out=[]
    for mask in range(1<<(R-1)):
        S=tuple(i+1 for i in range(R-1) if mask>>i&1)
        k=len(S)
        total=0
        for u in weak_ranks(ra,k):
            au=flag_weight(a,u,ra)
            for cut in (range(k+1) if coloop else [k]):
                v=tuple(S[j]-u[j]-int(j>=cut) for j in range(k))
                if any(t<0 or t>rb for t in v): continue
                if any(v[j]>v[j+1] for j in range(k-1)): continue
                total += au*flag_weight(b,v,rb)
        out.append(total)
    return out

def dual_from_flags(a,R):
    beta=list(a)
    for i in range(R-1):
        for m in range(1<<(R-1)):
            if m>>i&1: beta[m] -= beta[m^(1<<i)]
    g=[0]*((R-1)//2+1)
    full=(1<<(R-1))-1
    for m in range(1<<max(R-2,0)):
        if not (m&(m<<1)): g[m.bit_count()] += beta[full^m]
    G=sp.Poly(sum(v*x**i for i,v in enumerate(g)),x)
    P=sp.Poly(sum(v*x**i*(1+x)**(R-1-2*i) for i,v in enumerate(g)),x)
    return g,G,P

def gaussian(d,a,q):
    if not 0<=a<=d: return 0
    ans=1
    for i in range(a):
        ans=ans*(q**(d-i)-1)//(q**(i+1)-1)
    return ans
'''
with open("dual_helpers.py","w") as f:
    f.write(source)
exec(source)

found=False
for q in [3,11,47,97,512,10007]:
    a=affine_flags(q,(q*q+1)//2)
    for coloop in [False,True]:
        for R in range(5,9+int(coloop)):
            flags=product_flags_two(a,a,R,coloop)
            g,G,P=dual_from_flags(flags,R)
            sf=G.sqf_part()
            real=sf.count_roots(-sp.oo,sp.oo)
            nonreal=real<sf.degree()
            print("q",q,"coloop",coloop,"rank",R,
                  "nonreal",nonreal,flush=True)
            if nonreal:
                print("EXACT POLYNOMIAL",P.as_expr())
                print("GAMMA",g)
                print("GAMMA DISTINCT REAL ROOT COUNT",real)
                print("GAMMA DISCRIMINANT",sp.discriminant(G.as_expr(),x))
                found=True
                break
        if found: break
    if found: break
print("FOUND",found)
```

