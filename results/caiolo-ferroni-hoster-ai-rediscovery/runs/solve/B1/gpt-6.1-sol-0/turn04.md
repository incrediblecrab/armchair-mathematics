```python
code = r'''
from math import comb
from functools import lru_cache
import sympy as sp
import numpy as np
x=sp.symbols("x")

def gaussian(n,k,q):
    if k<0 or k>n: return 0
    a=b=1
    for i in range(k):
        a*=q**(n-i)-1
        b*=q**(k-i)-1
    return a//b

def affine_flags(q,m):
    A=q**4; B=q**3*(q**3+q*q+q+1); C=q*q*(q*q+1)*(q*q+q+1)
    U=A*comb(m,2)+comb(m,3)
    return {0:1,1:A+m,2:B+A*m+comb(m,2),4:C+U,
            3:q*B+2*A*m+2*comb(m,2),
            5:q*q*C+m*q*q*(q*q+1)+3*U,
            6:(q*q+q)*C+m*q**4*(q*q+1)+3*U,
            7:q*(q*q+q)*C+2*m*q**4*(q*q+1)+6*U}

def gab_flags(q):
    m=q**3; b=q**9; s=q*q+q+1
    A,B,C=[gaussian(6,k,q) for k in (1,2,3)]
    U=m*B-b*s; V=A*comb(m,2)+comb(m,3)
    return {0:1,1:A+m,2:B+A*m+comb(m,2),4:C+U+V,
            3:(q+1)*B+2*A*m+2*comb(m,2),
            5:s*C+b+(q+2)*U+3*V,
            6:s*C+s*b+(q+2)*U+3*V,
            7:(q+1)*s*C+2*s*b+3*(q+1)*U+6*V}

def projective_flags(q,N):
    @lru_cache(None)
    def a(d,n,S):
        if not S: return 1
        s=S.bit_length()
        return sum(gaussian(d,i,q)*comb(n,s-i)*a(i,s-i,S^(1<<(s-1)))
                   for i in range(max(0,s-n),min(d,s)+1))
    blocks=q**6*comb(N,4)
    return {S:a(6,N,S)+(blocks*(a(3,4,S^32)-a(3,4,S)) if S&32 else 0)
            for S in range(64)}

def beta_flags(a,r):
    beta=[a[S] for S in range(1<<(r-1))]
    for i in range(r-1):
        for S in range(1<<(r-1)):
            if S>>i&1: beta[S]-=beta[S^(1<<i)]
    return beta

def gamma_dual(a,r):
    beta=beta_flags(a,r)
    g=[0]*((r-1)//2+1); full=(1<<(r-1))-1
    for S in range(1<<max(0,r-2)):
        if not (S&(S<<1)): g[S.bit_count()]+=beta[full^S]
    return g

def from_gamma(g,d):
    H=[0]*(d+1)
    for i,c in enumerate(g):
        for j in range(d-2*i+1): H[i+j]+=c*comb(d-2*i,j)
    return H

def pmul(a,b,limit):
    c=[0]*min(limit+1,len(a)+len(b)-1)
    for i,ai in enumerate(a[:len(c)]):
        if ai:
            for j in range(min(len(b),len(c)-i)): c[i+j]+=ai*b[j]
    return c

def ppow(a,n,limit):
    z=[1]
    while n:
        if n&1: z=pmul(z,a,limit)
        n//=2
        if n: a=pmul(a,a,limit)
    return z

def chi_basis(flags,r):
    T=[[0]*(r+1) for _ in range(r+1)]
    for S in range(1<<(r-1)):
        ranks=[0]+[i for i in range(1,r) if S>>(i-1)&1]+[r]
        ds=[b-a for a,b in zip(ranks,ranks[1:])]; l=len(ds)
        for C in range(1<<(l-1)):
            ends=[i for i in range(l-1) if C>>i&1]+[l-1]
            k=len(ends); p=[1]
            for i in ends: p=pmul(p,[-1]+[0]*(ds[i]-1)+[1],r)
            scale=flags[S]*(-1)**(r+l-k)
            for i,c in enumerate(p): T[k][i]+=scale*c
    return T

def dual_sum(T,r,n,coloops=0):
    D=r*n+coloops-1; H=[0]*(D+1)
    for m in range(1,D+2):
        Q=[sum(comb(m,k)*T[k][i] for k in range(1,min(r,m)+1))
           for i in range(r+1)]
        p=ppow(Q,n,D-m+1)
        if coloops:
            p=pmul(p,[m**coloops*(-1)**j*comb(coloops,j)
                      for j in range(min(coloops,D-m+1)+1)],D-m+1)
        for i,c in enumerate(p):
            H[m-1+i]+=c
            if m+i<=D: H[m+i]-=c
    assert H==H[::-1], (r,n,coloops,H)
    return H

def gamma(H):
    d=len(H)-1; res=H[:]; g=[]
    for i in range(d//2+1):
        a=res[i]; g.append(a)
        for j in range(d-2*i+1): res[i+j]-=a*comb(d-2*i,j)
    assert not any(res)
    return g

def test(H,label,force=False):
    g=gamma(H); scale=max(abs(c) for c in g)
    rr=np.roots([float(c/scale) for c in g[::-1]])
    suspect=any(abs(z.imag)>1e-5*(1+abs(z.real)) or z.real>1e-7 for z in rr)
    bad=[i for i in range(1,len(H)-1) if H[i]**2<H[i-1]*H[i+1]]
    if suspect or bad or force:
        P=sp.Poly.from_list(g[::-1],x)
        count=P.count_roots(-sp.oo,0)
        print("CHECK",label,"gamma degree",P.degree(),"negative roots",count,"LC failures",bad,flush=True)
        if count<P.degree():
            print("COUNTEREXAMPLE",label,"\nH =",H,"\ngamma =",g,flush=True)
            return True
    return False
'''
with open("dual_research.py","w") as f: f.write(code)
exec(code)
import time
start=time.time()
# Independent low-rank and Boolean checks of the power-series formula.
a={0:1,1:4,2:6,3:12}
assert dual_sum(chi_basis(a,3),3,1)==[3,11,3]
assert dual_sum(chi_basis({0:1},1),1,4)==[1,11,11,1]
print("Power-series formula verified on U_3,4 and Boolean rank 4.",flush=True)
found=False
for family,q in (("klein",3),("klein",97),("klein",1009),
                 ("packing",3),("packing",81),("packing",1009),
                 ("gab",2),("gab",81),("gab",1009)):
    a=gab_flags(q) if family=="gab" else affine_flags(q,(q*q+1)//2 if family=="klein" else q*q+q+1)
    T=chi_basis(a,4)
    assert gamma(dual_sum(T,4,1))==gamma_dual(a,4)
    for n,c in [(n,0) for n in (2,3,4,6,8,10)]+[(n,c) for n in (1,2) for c in (1,2,3,5,8)]:
        if test(dual_sum(T,4,n,c),(family,q,n,c)):
            found=True; break
    vals=[sum(comb(m,k)*T[k][0] for k in range(1,min(4,m)+1)) for m in range(1,101)]
    defects=[m+1 for m in range(1,99) if vals[m]**2<vals[m-1]*vals[m+1]]
    print("finished",family,q,"reciprocal-zeta failures",defects,"seconds",round(time.time()-start,2),flush=True)
    if found or time.time()-start>200: break
if not found:
    for q in (2,3,5,11,37,97,512,1009,10007):
        for N in sorted(set((4,q**2,q**3//2,q**3))):
            if N<4 or N>q**3: continue
            a=projective_flags(q,N); g=gamma_dual(a,7)
            if test(from_gamma(g,6),("projective",q,N)):
                found=True; break
        print("projective q",q,"seconds",round(time.time()-start,2),flush=True)
        if found: break
print("FOUND",found)
```
