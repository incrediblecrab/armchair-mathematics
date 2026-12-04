```python
from math import comb, gcd
from bisect import bisect_right
from collections import Counter
import numpy as np
from sympy import primerange

n, m, H = 8194, 8192, 4097
P = list(map(int, primerange(H + 1, n + 1)))
B = [1]
for k in range(n):
    B.append(B[-1] * (n-k) // (k+1))

# Normalize F(0)=0. Derive the endpoint and center constraints before folding.
parent = list(range(n+1))
def root(x):
    while x != parent[x]:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x
def tie(x,y):
    parent[root(y)] = root(x)
for i in range(4):
    tie(i,8191+i)
for i in range(3):
    tie(i,m+i)
assert all(root(k)==root(0) for k in (*range(4), *range(n-3,n+1)))

def row(b):
    Q = 1 << b
    step = 1 << max(0,14-b)
    return {k: ((-1 if k&1 else 1)*comb(m,k)) % Q
            for k in range(0,m+1,step)}
for b in (2,3):
    R = row(b)
    print("mod",1<<b,"row",R)
    if b==2:
        assert set(R)=={0,4096,8192} and R[4096]==2
        for i in range(3): tie(0,4096+i)
    else:
        assert R[2048]==R[6144]==4
        for i in range(3): tie(2048+i,6144+i)

# Use the full shifted rows through 2^10. D_1 and D_0+D_2 factor
# through shell sums; keep orientations unassigned. The quarter-grid
# ties imply S_2048=S_2050 and S_2049 is even.
Q=1024
R=row(10)
Z={k for k in range(H+1) if root(k)==root(0)}
assert Z=={0,1,2,3,4096,4097}
def rep(k): return 2048 if k==2050 else k
def domains(k):
    if k in Z: return (0,)
    if k==2049: return (0,2)
    return (0,1,2)
A={}
for k in range(H+1):
    if k in Z: continue
    a = R.get(k-1,0)
    b = R.get(k,0)+R.get(k-2,0)
    if a or b:
        h=rep(k)
        u,v=A.get(h,(0,0))
        A[h]=((u+a)%Q,(v+b)%Q)
print("folded sparse columns",len(A),"quarter columns",
      {k:A.get(k) for k in (2048,2049,2050)})

# Unknown suffix shell sums generate multiples of these gcds.
G=[[Q,Q] for _ in range(H+2)]
for k in range(H,-1,-1):
    G[k]=G[k+1].copy()
    if k in A:
        for j in (0,1):
            G[k][j]=gcd(G[k][j],A[k][j]*(2 if k==2049 else 1))

def half(weights,ds,p):
    x=np.array([0],np.int64); y=x.copy()
    for (a,b),vals in zip(weights,ds):
        x=np.concatenate([(x+t*a)%p for t in vals])
        y=np.concatenate([(y+t*b)%p for t in vals])
    return x,y

stats=Counter(); hard=[]; live=[]
# All initially possible first occupied shell depths; 2050 cannot be
# first, since its sum equals that at 2048.
for d in range(4,4096):
    if d==2050:
        stats["quarter tie"]+=1
        continue
    p=P[bisect_right(P,n-d)-1]; r=n-p
    assert d<=r<H
    if r-d+1>23:
        hard.append(d)
        continue
    ds=[domains(k) for k in range(d,r+1)]
    ds[0]=tuple(t for t in ds[0] if t)
    W=[]
    for k in range(d,r+1):
        a=B[k]*(-1 if k&1 else 1)%p
        W.append((a,a*(2*k-n)**2%p))
    mid=len(W)//2
    x,y=half(W[:mid],ds[:mid],p)
    u,v=half(W[mid:],ds[mid:],p)
    L=x*p+y; order=np.argsort(L); L=L[order]
    T=(-u%p)*p+(-v%p)
    lo=np.searchsorted(L,T); hi=np.searchsorted(L,T,'right')
    ii=np.flatnonzero(hi>lo)
    if not len(ii):
        stats["first prime"]+=1
        continue
    def unpack(idx,seq):
        out=[]
        for vals in seq:
            idx,j=divmod(idx,len(vals)); out.append(vals[j])
        return out
    hits=0
    for z in ii:
        right=unpack(int(z),ds[mid:])
        for w in order[lo[z]:hi[z]]:
            s=unpack(int(w),ds[:mid])+right
            def val(k):
                return 0 if k<d else s[k-d]
            if r>=2050 and d<=2050 and val(2048)!=val(2050):
                continue
            t=[0,0]
            for k in range(d,r+1):
                if k in A:
                    for j in (0,1): t[j]+=s[k-d]*A[k][j]
            if all(t[j]%G[r+1][j]==0 for j in (0,1)):
                hits+=1
    if hits:
        live.append((d,p,r,hits))
    else:
        stats["dyadic at first prime"]+=1
print("first pass",dict(stats),"deferred lengths",len(hard),
      "surviving depths",len(live),"surviving prefixes",sum(z[3] for z in live))
print("deferred depths",hard)
print("surviving (depth,prime,last depth,prefixes)",live)
```


