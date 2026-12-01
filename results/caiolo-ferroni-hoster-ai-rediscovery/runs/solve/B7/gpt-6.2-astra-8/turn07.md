```python
# A q-cone with its center partly deleted: for each projective point of a
# represented base, keep ALL its lifts modulo a k-space K. Inside K retain
# precisely the points of a fixed l-space L (0 <= l <= k).
# Flat types above nonzero base B: (u,v,B), u=dim(U), v=dim(U intersect L),
# U=W intersect K. The affine fiber in W spans U by differences. Over the
# zero base, only subspaces of L occur. Hence finite-field subspace counts
# suffice, even when there are enormously many points.
from math import comb,log,exp
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def G(n,k,q):
    if not 0<=k<=n:return 0
    return 1 if k==0 or k==n else G(n-1,k-1,q)+q**k*G(n-1,k,q)
def base(r,n,q,t):
    def z(i,j):
        if j>i:return 0
        if t=='U':return comb(n if i==r and j<r else i,j)
        if t=='P':return G(i,j,q)
        return 1 if not j else q**(i-j)*G(i-1,j-1,q)
    return list(range(r+1)),[[z(i,j) for j in range(i+1)] for i in range(r+1)]
def truncate(A,d):
    r,Z=A
    if r[-1]<=d:return A
    I=[i for i,t in enumerate(r) if t<d]+[len(r)-1]
    return [r[i] for i in I[:-1]]+[d],[[Z[i][j] for j in I if j<=i] for i in I]
def cone(A,k,l,q):
    r,Z=A
    pts=sorted([(u,v,b) for u in range(k+1) for v in range(max(0,u-k+l),min(u,l)+1)
                for b in range(len(r)) if b or u==v],key=lambda p:p[0]+r[p[2]])
    def z(u,v,b,i,j,c):
        if i>u or j>v or i-j>u-v or c>b:return 0
        return G(v,j,q)*G(u-v,i-j,q)*q**((v-j)*(i-j)+(u-i)*r[c])*Z[b][c]
    return [u+r[b] for u,v,b in pts],[[z(*p,*s) for s in pts[:i+1]] for i,p in enumerate(pts)]
def calc(A):
    r,Z=A; fs=[[1]]
    for i in range(1,len(r)):
        t=r[i]; D=[0]*(t+2); h=[0]*(t+1)
        for j,c in enumerate(Z[i][:-1]):
            if c:
                d=t-r[j]; w=(-1)**(d+1)*c
                for a,x in enumerate(fs[j]):
                    u=w*x;D[a]+=u;D[a+d+1]-=u
                    if i==len(r)-1:h[a+d]-=u
        f=[];s=0
        for v in D[:-1]:s+=v; f.append(s)
        fs.append(f)
    h=[a+b for a,b in zip(h,f)][:-1]
    assert h==h[::-1]
    g=[]; d=len(h)-1
    for j in range(d//2+1):
        g.append(h[j]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return h,g
def score(g):
    L=list(map(log,g));d=len(L)-1;s=(L[0]-L[-1])/d
    z=np.roots([exp(L[j]-L[0]+s*j) for j in range(d,-1,-1)])
    if max(abs(z.imag)/abs(z))>1.e-7:return -1
    a=sorted(-z.real)
    return min(log(v/u) for u,v in zip(a,a[1:]))
rng=random.Random(3106)
best=None; total=0
for it in range(2350):
    q=rng.choice([2,3,7,31,257,1009,65537])
    d=rng.randint(5,18);r=rng.randint(1,d); t=rng.choice('UPA')
    n=rng.choice([r,r+1,max(r,min(2*r,q)),max(r,q)])
    A=base(r,n,q,t); desc=[(t,r,n,q)]
    for k in range(rng.randint(1,3)):
        u=rng.randint(1,max(2,d-r+2));l=rng.randrange(u+1)
        if len(A[0])*(l+1)*(u-l+1)>105:break
        A=cone(A,u,l,q);r=min(d,r+u);A=truncate(A,r);desc.append(('lift',u,l,'truncate',r))
    if r<5:continue
    h,g=calc(A);v=score(g);total+=1
    if best is None or v<best[0]:best=v,desc,g
    if v<0:break
print("Screens:",total,"; smallest log-root gap, construction:",best[:2])
if best[0]<0:print("Gamma:",best[-1])
```
