```python
from functools import lru_cache
from math import comb
import sympy as sp

x = sp.Symbol("x")

def affine_flags(q, m):
    N1 = q**4
    N2 = q**3*(q**3+q**2+q+1)
    N3 = q**2*(q**2+1)*(q**2+q+1)
    a = [0]*8
    a[0] = 1
    a[1] = N1+m
    a[2] = N2+N1*m+comb(m,2)
    a[4] = N3+N1*comb(m,2)+comb(m,3)
    a[3] = q*N2+2*N1*m+2*comb(m,2)
    a[5] = q*q*N3+m*q*q*(q*q+1)+3*N1*comb(m,2)+3*comb(m,3)
    a[6] = (q*q+q)*N3+m*q**4*(q*q+1)+3*N1*comb(m,2)+3*comb(m,3)
    a[7] = q*(q*q+q)*N3+2*m*q**4*(q*q+1)+6*N1*comb(m,2)+6*comb(m,3)
    return (4, tuple(a))

@lru_cache(None)
def product_structure(r,s):
    entries = []
    for A in range(1 << (r-1)):
        aa = [0]+[i for i in range(1,r) if A>>(i-1)&1]+[r]
        for B in range(1 << (s-1)):
            bb = [0]+[i for i in range(1,s) if B>>(i-1)&1]+[s]
            counts = {}
            def rec(i,j,mask):
                if i == len(aa)-1 and j == len(bb)-1:
                    counts[mask] = counts.get(mask,0)+1
                    return
                for di,dj in ((1,0),(0,1),(1,1)):
                    ni,nj = i+di,j+dj
                    if ni >= len(aa) or nj >= len(bb):
                        continue
                    k = aa[ni]+bb[nj]
                    rec(ni,nj,mask | ((1 << (k-1)) if k < r+s else 0))
            rec(0,0,0)
            entries.extend((A,B,C,n) for C,n in counts.items())
    return entries

def product(P,Q):
    r,a = P
    s,b = Q
    out = [0]*(1 << (r+s-1))
    for A,B,C,n in product_structure(r,s):
        out[C] += a[A]*b[B]*n
    return (r+s,tuple(out))

def truncate(P,k):
    r,a = P
    assert 1 <= k <= r
    return (k,a[:1 << (k-1)])

def dual_gamma(P, augmented=False):
    r,a = P
    b = list(a)
    for i in range(r-1):
        for S in range(1 << (r-1)):
            if S>>i&1:
                b[S] -= b[S^(1<<i)]
    g = [0]*((r if augmented else r-1)//2+1)
    full = (1 << (r-1))-1
    for S in range(1 << (r-1)):
        if S & (S<<1):
            continue
        if not augmented and S & (1 << (r-2)):
            continue
        g[S.bit_count()] += b[full^S]
    return g

def poly_from_gamma(g,d):
    return sp.Poly(sum(c*x**i*(1+x)**(d-2*i) for i,c in enumerate(g)),x)

# Sanity checks against the supplied paper.
U34 = (3,(1,4,6,12))
print("U_3,4:",poly_from_gamma(dual_gamma(U34),2).as_expr())
B = (1,(1,))
BB = B
for _ in range(3):
    BB = product(BB,B)
print("Boolean rank 4:",poly_from_gamma(dual_gamma(BB),3).as_expr())

found = False
for q in (3,5,9,17,37,47,81,97,257,1009):
    M = affine_flags(q,(q*q+1)//2)
    MM = product(M,M)
    MMC = product(MM,B)
    for name,P in (("MM",MM),("MM+coloop",MMC)):
        for k in range(5,P[0]+1):
            T = truncate(P,k)
            for aug in (False,True):
                g = dual_gamma(T,aug)
                G = sp.Poly.from_list(list(reversed(g)),x)
                disc = sp.discriminant(G)
                if disc < 0:
                    print("NEGATIVE DISCRIMINANT",q,name,"rank",k,"aug",aug,
                          "gamma",g,"disc sign",-1)
                    if not aug:
                        print("EXACT POLYNOMIAL",poly_from_gamma(g,k-1).as_expr())
                        found = True
    print("q",q,"done; H* gamma at rank 7:",dual_gamma(truncate(MMC,7)))
    if found:
        break
print("Found nonaugmented counterexample:",found)
```

