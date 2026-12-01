```python
from itertools import combinations
import numpy as np
import time

def pmul(a,b,limit=None):
    if limit is None: limit=len(a)+len(b)-2
    c=[0]*(min(limit+1,len(a)+len(b)-1))
    for i,ai in enumerate(a):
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

def chi_power_basis(flags,r):
    # T[k] = ((chi-delta)^k)_[0,1], with the rank sign included.
    T=[[0]*(r+1) for _ in range(r+1)]
    for S in range(1<<(r-1)):
        ranks=[0]+[i for i in range(1,r) if S>>(i-1)&1]+[r]
        ds=[b-a for a,b in zip(ranks,ranks[1:])]
        l=len(ds)
        for C in range(1<<(l-1)):
            ends=[i for i in range(l-1) if C>>i&1]+[l-1]
            k=len(ends)
            p=[1]
            for i in ends:
                factor=[-1]+[0]*(ds[i]-1)+[1]
                p=pmul(p,factor)
            scale=flags[S]*(-1)**(r+l-k)
            for i,c in enumerate(p): T[k][i]+=scale*c
    return T

def dual_sum_polynomial(T,r,n):
    D=r*n-1
    H=[0]*(D+1)
    for m in range(1,D+2):
        Q=[sum(comb(m,k)*T[k][i] for k in range(1,min(r,m)+1))
           for i in range(r+1)]
        p=ppow(Q,n,D-m+1)
        for i,c in enumerate(p):
            H[m-1+i]+=c
            if m+i<=D: H[m+i]-=c
    assert H==H[::-1], ("not symmetric",r,n)
    return H

def gamma_from_pal(H):
    d=len(H)-1
    residual=H[:]
    g=[]
    for i in range(d//2+1):
        a=residual[i]
        g.append(a)
        for j in range(d-2*i+1):
            residual[i+j]-=a*comb(d-2*i,j)
    assert not any(residual)
    return g

def numerical_nonreal(g):
    scale=max(abs(c) for c in g)
    rr=np.roots([float(c/scale) for c in g[::-1]])
    return max((abs(z.imag)/(1+abs(z.real)) for z in rr),default=0)>1e-6

start=time.time()
candidates=[]
for family,q in (("klein",3),("klein",47),("klein",97),("klein",1009),
                 ("packing",3),("packing",81),("packing",1009),
                 ("gab",2),("gab",37),("gab",81),("gab",1009)):
    a=gab_flags(q) if family=="gab" else affine_flags(q,(q*q+1)//2 if family=="klein" else q*q+q+1)
    T=chi_power_basis(a,4)
    assert gamma_from_pal(dual_sum_polynomial(T,4,1))==gamma_dual(a,4)
    assert gamma_from_pal(dual_sum_polynomial(T,4,2))==gamma_dual(product_flags(a,4,a,4),8)
    for n in (2,3,4,5,6,8,10,12):
        H=dual_sum_polynomial(T,4,n)
        g=gamma_from_pal(H)
        bad_lc=[i for i in range(1,len(H)-1) if H[i]**2<H[i-1]*H[i+1]]
        if bad_lc or numerical_nonreal(g):
            candidates.append((family,q,n,H,g,bad_lc))
            print("CANDIDATE",family,q,n,"LC failures",bad_lc,"gamma",g,flush=True)
            P=sp.Poly.from_list(g[::-1],x)
            print("exact negative-real-root count:",P.count_roots(-sp.oo,0),
                  "degree:",P.degree(),flush=True)
            if P.count_roots(-sp.oo,0)<P.degree():
                print("EXACT COUNTEREXAMPLE",family,q,n,"H =",H,flush=True)
                break
    print("finished",family,q,"elapsed",round(time.time()-start,2),flush=True)
    if candidates: break
print("Candidates:",len(candidates))
```

