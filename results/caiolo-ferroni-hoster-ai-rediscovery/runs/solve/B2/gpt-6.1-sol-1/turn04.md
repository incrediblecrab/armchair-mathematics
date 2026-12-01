```python
import math, itertools, time, sys
from pathlib import Path
import numpy as np
import sympy as sp
sys.set_int_max_str_digits(100000)

def affine_flags(q,m):
    a=q**4; b=q**3*(q**3+q*q+q+1)
    c=q*q*(q*q+1)*(q*q+q+1)
    u=math.comb(m,2); v=math.comb(m,3)
    return {0:1,1:a+m,2:b+a*m+u,4:c+a*u+v,
            3:q*b+2*a*m+2*u,
            5:q*q*c+m*q*q*(q*q+1)+3*a*u+3*v,
            6:(q*q+q)*c+m*q**4*(q*q+1)+3*a*u+3*v,
            7:q*(q*q+q)*c+2*m*q**4*(q*q+1)+6*a*u+6*v}

def mul(a,b,limit=None):
    if limit is None: limit=len(a)+len(b)-2
    c=[0]*(min(limit,len(a)+len(b)-2)+1)
    for i,x in enumerate(a):
        if i>limit:break
        if x:
            for j,y in enumerate(b[:limit-i+1]):
                c[i+j]+=x*y
    return c

def power(a,n,limit):
    ans=[1]
    while n:
        if n&1: ans=mul(ans,a,limit)
        n//=2
        if n:a=mul(a,a,limit)
    return ans

def kernel_powers_basis(alpha,r):
    # B[k] = (-1)^r times the global entry of (chi-delta)^k.
    B=[[0]*(r+1) for _ in range(r+1)]
    for S,count in alpha.items():
        ranks=[0]+[i+1 for i in range(r-1) if S>>i&1]+[r]
        gaps=[b-a for a,b in zip(ranks,ranks[1:])]
        length=len(gaps)
        for cuts in range(1<<(length-1)):
            chosen=[gaps[-1]]+[gaps[i] for i in range(length-1) if cuts>>i&1]
            k=len(chosen); p=[1]
            for d in chosen:
                p=mul(p,[-1]+[0]*(d-1)+[1])
            scale=count*(-1)**(length-k+r)
            for i,v in enumerate(p):B[k][i]+=scale*v
    return B

def Q(B,m):
    return [sum(math.comb(m,k)*B[k][j]
                for k in range(1,min(m,len(B)-1)+1))
            for j in range(len(B))]

def dual_direct(B,r,n,coloops=0):
    R=r*n+coloops; d=R-1; half=d//2
    h=[0]*(half+1)
    for m in range(1,half+2):
        p=power(Q(B,m),n,half-m+1)
        if coloops:
            p=mul(p,[(-1)**k*math.comb(m*coloops,k)
                     for k in range(min(m*coloops,half-m+1)+1)],
                  half-m+1)
        for k,v in enumerate(p):
            if k+m-1<=half:h[k+m-1]+=v
            if k+m<=half:h[k+m]-=v
    g=[]
    for i,v in enumerate(h):
        g.append(v-sum(g[k]*math.comb(d-2*k,i-k) for k in range(i)))
    return h+h[-(2 if d%2==0 else 1)::-1],g

def real_root_count(poly):
    return sum(mult*f.count_roots(-sp.oo,sp.oo)
               for f,mult in poly.sqf_list()[1])

# Save reusable exact routines; each sandbox turn starts a new Python process.
Path("dual_common.py").write_text(
    Path(__file__).read_text().split("# SAVE_BOUNDARY")[0]
)
# SAVE_BOUNDARY

def boolean_flags(r):
    ans={}
    for s in range(1<<(r-1)):
        ranks=[0]+[i+1 for i in range(r-1) if s>>i&1]+[r]
        ans[s]=math.factorial(r)//math.prod(
            math.factorial(b-a) for a,b in zip(ranks,ranks[1:]))
    return ans

print("Boolean control:",
      dual_direct(kernel_powers_basis(boolean_flags(4),4),4,1)[0])
assert dual_direct(kernel_powers_basis(boolean_flags(4),4),4,1)[0]==[1,11,11,1]

x=sp.Symbol("x")
start=time.monotonic()
trials=0; hits=[]
for q in (3,5,11,31,97,509,1009):
    for m in (0,1,(q*q+1)//2,q*q+q+1):
        B=kernel_powers_basis(affine_flags(q,m),4)
        for n in range(1,11):
            for c in (0,1,2,4):
                h,g=dual_direct(B,4,n,c)
                trials+=1
                bad=next((j for j in range(1,len(h)-1)
                          if h[j]**2<h[j-1]*h[j+1]),None)
                roots=np.roots([float(v/max(g)) for v in reversed(g)])
                suspect=any(abs(z.imag)>1e-5*max(1,abs(z.real))
                            for z in roots)
                if bad is not None or suspect:
                    poly=sp.Poly.from_list(list(reversed(g)),x)
                    real=real_root_count(poly)
                    if real<poly.degree():
                        print("EXACT CANDIDATE: q,m,copies,coloops =",q,m,n,c)
                        print("gamma degree / real roots =",poly.degree(),real)
                        print("log-concavity failure index =",bad)
                        print("dual Chow coefficients =",h)
                        print("gamma coefficients =",g)
                        hits.append((q,m,n,c,h,g))
                if hits or time.monotonic()-start>230:break
            if hits or time.monotonic()-start>230:break
        if hits or time.monotonic()-start>230:break
    if hits or time.monotonic()-start>230:break
print("Trials:",trials,"exact hits:",len(hits),
      "elapsed seconds:",round(time.monotonic()-start,2))
```
