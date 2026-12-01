```python
# Use quadrics rather than unions of linear spaces. In a finite orthogonal
# space take projective points of any prescribed collection of norm classes
# (zero, square, nonsquare). Orthogonal group orders count subspaces by type.
from functools import lru_cache
from collections import Counter
from math import comb,prod
from itertools import accumulate
import time, numpy as np, sympy as sp
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def neg(q):return (-1)**((q-1)//2)
def dets(n):return (1,-1) if n else (1,)
@C
def group(n,e,q):
    if not n:return 1
    m=n//2
    if n%2:return 2*q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))
    return 2*q**(m*(m-1))*(q**m-e*neg(q)**m)*prod(q**(2*i)-1 for i in range(1,m))
@C
def pts(b,n,e,q,mask):
    if not n:return ((q**b-1)//(q-1)) if mask&1 else 0
    m=n//2;sig=e*neg(q)**m
    v=q**(n-1)
    h=0 if n%2 else sig*q**(m-1)
    zero=q**b*(v+(q-1)*h)-1
    odd=sig*q**m if n%2 else 0
    sq=q**b*((q-1)//2)*(v-h+odd)
    ns=q**b*((q-1)//2)*(v-h-odd)
    return sum(a for i,a in enumerate((zero,sq,ns)) if mask&(1<<i))//(q-1)
@C
def sub(b,n,e,j,q):
    out=Counter()
    for z in range(max(0,j-n),min(j,b)+1):
        k=j-z
        lift=gb(b,z,q)*q**(k*(b-z))
        iso=1
        for y in range(min(k,n-k)+1):
            N=n-2*y;E=e*neg(q)**y;w=k-y
            if not iso:break
            for d in dets(w):
                if E*d not in dets(N-w):continue
                out[z+y,w,d]+=lift*iso*(group(N,E,q)//(group(w,d,q)*group(N-w,E*d,q)))
            iso=iso*pts(0,N,E,q,1)//gb(y+1,1,q)
    assert sum(out.values())==gb(b+n,j,q)
    return out
@C
def spans(b,n,e,q,mask):
    if not b+n:return True
    p=pts(b,n,e,q,mask)
    return all(pts(*u,q,mask)<p for u,N in sub(b,n,e,b+n-1,q).items() if N)
@C
def fh(b,n,e,q,mask,r):
    if not r:return (1,),(1,)
    dd=[0]*(r+2);corr=[0]*(r+1)
    for j in range(r):
        z=r-j
        for u,N in sub(b,n,e,j,q).items():
            if not N or not spans(*u,q,mask):continue
            w=(-1)**(z+1)*N
            for i,v in enumerate(fh(*u,q,mask,j)[0]):
                v*=w;dd[i]+=v;dd[i+z+1]-=v;corr[i+z]-=v
    f=tuple(accumulate(dd[:-1]));h=tuple(x+y for x,y in zip(f,corr))
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return f,h[:-1]
def check(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    if len(g)==3:return g[1]**2>=4*g[0]*g[2],g
    D=len(g)-1;a=[v*g[0]**i*g[1]**(D-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True,g
    p=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in p.sqf_list()[1]),g
start=time.monotonic();ct=0
for R in range(5,21):
    for q in (3,5,11,101):
        for b in {0,1,R//2,R-2}:
            for e in dets(R-b):
                for mask in (1,2,3,6):
                    if not spans(b,R-b,e,q,mask):continue
                    for r in {R,max(5,R-1),max(5,R//2)}:
                        h=fh(b,R-b,e,q,mask,r)[1];ok,g=check(h);ct+=1
                        if not ok:
                            print("EXACT FAILURE: radical,nondeg-dim,det,q,mask,r",b,R-b,e,q,mask,r,h,g);raise SystemExit
    if time.monotonic()-start>110:break
print("Exactly checked",ct,"quadric configurations and truncations through dimension",R)
```
