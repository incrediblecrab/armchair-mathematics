```python
from math import comb
from functools import lru_cache
import sympy as sp

x = sp.symbols("x")

def affine_flags(q, m):
    N1=q**4
    N2=q**3*(q**3+q*q+q+1)
    N3=q*q*(q*q+1)*(q*q+q+1)
    T=N1*comb(m,2)+comb(m,3)
    return {
        0:1, 1:N1+m, 2:N2+N1*m+comb(m,2), 4:N3+T,
        3:q*N2+2*N1*m+2*comb(m,2),
        5:q*q*N3+m*q*q*(q*q+1)+3*T,
        6:(q*q+q)*N3+m*q**4*(q*q+1)+3*T,
        7:q*(q*q+q)*N3+2*m*q**4*(q*q+1)+6*T
    }

def gaussian(n,k,q):
    if k<0 or k>n: return 0
    a=b=1
    for i in range(k):
        a*=q**(n-i)-1
        b*=q**(k-i)-1
    return a//b

def gab_flags(q):
    m=q**3; b=q**9; s=q*q+q+1
    N1,N2,N3=[gaussian(6,k,q) for k in (1,2,3)]
    U=m*N2-b*s
    T=N1*comb(m,2)+comb(m,3)
    return {
        0:1, 1:N1+m, 2:N2+N1*m+comb(m,2), 4:N3+U+T,
        3:(q+1)*N2+2*N1*m+2*comb(m,2),
        5:s*N3+b+(q+2)*U+3*T,
        6:s*N3+s*b+(q+2)*U+3*T,
        7:(q+1)*s*N3+2*s*b+3*(q+1)*U+6*T
    }

@lru_cache(None)
def product_structure(r,s):
    terms={}
    for A in range(1<<(r-1)):
        aa=[0]+[i for i in range(1,r) if A>>(i-1)&1]+[r]
        for B in range(1<<(s-1)):
            bb=[0]+[i for i in range(1,s) if B>>(i-1)&1]+[s]
            def visit(i,j,mask):
                if i==len(aa)-1 and j==len(bb)-1:
                    ts=terms.setdefault(mask,{})
                    ts[A,B]=ts.get((A,B),0)+1
                    return
                for di,dj in ((1,0),(0,1),(1,1)):
                    ni,nj=i+di,j+dj
                    if ni<len(aa) and nj<len(bb):
                        k=aa[ni]+bb[nj]
                        visit(ni,nj,mask | ((1<<(k-1)) if 0<k<r+s else 0))
            visit(0,0,0)
    return terms

def product_flags(a,r,b,s):
    return {M:sum(c*a[A]*b[B] for (A,B),c in ts.items())
            for M,ts in product_structure(r,s).items()}

def gamma_dual(a,r):
    beta=[a.get(S,0) for S in range(1<<(r-1))]
    for i in range(r-1):
        for S in range(1<<(r-1)):
            if S>>i&1: beta[S]-=beta[S^(1<<i)]
    g=[0]*((r-1)//2+1)
    full=(1<<(r-1))-1
    for S in range(1<<max(0,r-2)):
        if not (S&(S<<1)):
            g[S.bit_count()]+=beta[full^S]
    return g

def discr(g):
    return int(sp.discriminant(sum(c*x**i for i,c in enumerate(g)),x))

found=[]
for family in ("klein","packing","gab"):
    for q in (2,3,5,9,37,47,81,97,512,1009):
        if family=="klein" and q%2==0: continue
        a= gab_flags(q) if family=="gab" else affine_flags(q,(q*q+1)//2 if family=="klein" else q*q+q+1)
        p=product_flags(a,4,a,4)
        pc=product_flags(p,8,{0:1},1)
        for label,flags,r in (("square",p,8),("tr7-square",p,7),("tr7-square-coloop",pc,7)):
            g=gamma_dual(flags,r)
            D=discr(g)
            if D<0:
                found.append((family,q,label,g,D))
        if q in (3,97):
            print(family,q,"gamma tr7 =",gamma_dual(p,7), "discriminant sign",sp.sign(discr(gamma_dual(p,7))))
print("COUNTEREXAMPLES:",len(found))
if found:
    print(found[0])
```

