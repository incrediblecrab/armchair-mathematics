```python
from math import comb
from functools import lru_cache
import sympy as sp
import numpy as np
import time

x=sp.symbols("x")
def gaussian(n,k,q):
    if k<0 or k>n: return 0
    a=b=1
    for i in range(k):
        a*=q**(n-i)-1
        b*=q**(k-i)-1
    return a//b

def affine_flags(q,m):
    A=q**4
    B=q**3*(q**3+q*q+q+1)
    C=q*q*(q*q+1)*(q*q+q+1)
    U=A*comb(m,2)+comb(m,3)
    return {0:1,1:A+m,2:B+A*m+comb(m,2),4:C+U,
            3:q*B+2*A*m+2*comb(m,2),
            5:q*q*C+m*q*q*(q*q+1)+3*U,
            6:(q*q+q)*C+m*q**4*(q*q+1)+3*U,
            7:q*(q*q+q)*C+2*m*q**4*(q*q+1)+6*U}

def gab_flags(q):
    m=q**3; b=q**9; s=q*q+q+1
    A,B,C=[gaussian(6,k,q) for k in (1,2,3)]
    U=m*B-b*s
    V=A*comb(m,2)+comb(m,3)
    return {0:1,1:A+m,2:B+A*m+comb(m,2),4:C+U+V,
            3:(q+1)*B+2*A*m+2*comb(m,2),
            5:s*C+b+(q+2)*U+3*V,
            6:s*C+s*b+(q+2)*U+3*V,
            7:(q+1)*s*C+2*s*b+3*(q+1)*U+6*V}

def pmul(a,b,limit):
    c=[0]*min(limit+1,len(a)+len(b)-1)
    for i,ai in enumerate(a[:len(c)]):
        if ai:
            for j in range(min(len(b),len(c)-i)):
                c[i+j]+=ai*b[j]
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
        ds=[b-a for a,b in zip(ranks,ranks[1:])]
        l=len(ds)
        for C in range(1<<(l-1)):
            ends=[i for i in range(l-1) if C>>i&1]+[l-1]
            k=len(ends); p=[1]
            for i in ends:
                p=pmul(p,[-1]+[0]*(ds[i]-1)+[1],r)
            scale=flags[S]*(-1)**(r+l-k)
            for i,c in enumerate(p): T[k][i]+=scale*c
    return T

def dual_sum(T,r,n,coloops=0):
    D=r*n+coloops-1
    H=[0]*(D+1)
    for m in range(1,D+2):
        Q=[sum(comb(m,k)*T[k][i] for k in range(1,min(r,m)+1))
           for i in range(r+1)]
        p=ppow(Q,n,D-m+1)
        if coloops:
            p=pmul(p,[(-1)**j*comb(m*coloops,j)
                      for j in range(min(m*coloops,D-m+1)+1)],D-m+1)
        for i,c in enumerate(p):
            H[m-1+i]+=c
            if m+i<=D: H[m+i]-=c
    assert H==H[::-1]
    return H

def gamma(H):
    d=len(H)-1; res=H[:]; g=[]
    for i in range(d//2+1):
        a=res[i]; g.append(a)
        for j in range(d-2*i+1): res[i+j]-=a*comb(d-2*i,j)
    assert not any(res)
    return g

def test(H,label):
    g=gamma(H)
    scale=max(abs(c) for c in g)
    rr=np.roots([float(c/scale) for c in g[::-1]])
    suspect=any(abs(z.imag)>1e-5*(1+abs(z.real)) or z.real>1e-7 for z in rr)
    bad=[i for i in range(1,len(H)-1) if H[i]**2<H[i-1]*H[i+1]]
    if suspect or bad:
        P=sp.Poly.from_list(g[::-1],x)
        count=P.count_roots(-sp.oo,0)
        print("SUSPECT",label,"gamma degree",P.degree(),"negative roots",count,"LC failures",bad,flush=True)
        if count<P.degree():
            print("COUNTEREXAMPLE",label,"\nH =",H,"\ngamma =",g,flush=True)
            return True
    return False

start=time.time()
found=False
for family,q in (("klein",3),("klein",47),("klein",97),("klein",1009),
                 ("packing",3),("packing",81),("packing",1009),
                 ("gab",2),("gab",37),("gab",81),("gab",1009)):
    a=gab_flags(q) if family=="gab" else affine_flags(q,(q*q+1)//2 if family=="klein" else q*q+q+1)
    T=chi_basis(a,4)
    for n,c in [(n,0) for n in (1,2,3,4,6,8,10)]+[(n,c) for n in (1,2) for c in (1,2,3,5,8)]:
        H=dual_sum(T,4,n,c)
        if test(H,(family,q,n,c)):
            found=True; break
    vals=[sum(comb(m,k)*T[k][0] for k in range(1,5)) for m in range(1,101)]
    defects=[m+1 for m in range(1,99) if vals[m]**2<vals[m-1]*vals[m+1]]
    print("finished",family,q,"negative-zeta LC failures",defects,"seconds",round(time.time()-start,2),flush=True)
    if found or time.time()-start>260: break
print("FOUND",found)
```
