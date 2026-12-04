```python
from itertools import product
from functools import lru_cache
from math import comb, prod
from collections import Counter
import time
import numpy as np
import sympy as sp

start = time.monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
T = sp.Matrix([[sum((-1)**i*C(d,i)*C(16-d,j-i) for i in range(j+1))
                for d in (1,3,5,7)] for j in range(9)])
L = T*sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()*sp.diag(sp.Rational(1,32),1,1,1)
den = int(sp.ilcm(*(sp.denom(q) for q in L)))
rows = [[int(q*den) for q in row] for row in L.tolist()]
profiles = []
for k,n0,n1,n2 in product((85,86), range(2), range(17), range(121)):
    v = [k,2*n0-1,2*n1-16,2*n2-120]
    N = [n0,n1,n2]
    for j in range(3,9):
        t = den*C(16,j)+sum(a*b for a,b in zip(rows[j],v))
        if t%(2*den) or not 0 <= t <= 2*den*C(16,j): break
        N.append(t//(2*den))
    else: profiles.append((k,tuple(N)))

def partitions(n,hi=16):
    if not n: yield ()
    for a in range(min(n,hi),0,-1):
        for t in partitions(n-a,a): yield (a,)+t

pop = np.array([i.bit_count() for i in range(65536)], dtype=np.int16)
# Krawtchouk kernel divided by 8; the extension denominator is now 2048.
kernel = np.zeros(17,dtype=np.int64)
kernel[1::2] = [429,-33,9,-5,5,-9,33,-429]
CAP = 90000

def check(p):
    grid = list(product(*(range(a+1) for a in p)))
    def rep(s):
        return sum(s)<8 or (sum(s)==8 and s<tuple(a-b for a,b in zip(p,s)))
    E = [s for s in grid if sum(s)%2==0 and rep(s)]
    O = [s for s in grid if sum(s)%2==1 and rep(s)]
    w = [prod(C(a,b) for a,b in zip(p,s)) for s in E]
    reach = [1]*8
    for s in E+O:
        j=sum(s)
        if j<8: reach[j] |= reach[j]<<prod(C(a,b) for a,b in zip(p,s))
    valid=[(k,N) for k,N in profiles if all((reach[j]>>N[j])&1 for j in range(8))]
    if not valid: return
    bylayer = [[i for i,s in enumerate(E) if sum(s)==j] for j in (0,2,4,6,8)]
    offsets=np.cumsum([0]+list(p[:-1])).tolist()
    strides=np.cumprod([1]+[a+1 for a in p[:-1]]).tolist()
    def code(s): return sum(a*b for a,b in zip(s,strides))
    def point(s): return sum(((1<<b)-1)<<h for b,h in zip(s,offsets))
    U=np.arange(65536,dtype=np.int64)
    codes=sum(b*pop[(U>>h)&((1<<a)-1)].astype(np.int64) for h,a,b in zip(offsets,p,strides))
    ids=np.full(len(grid),-1,dtype=np.int32)
    ids[[code(s) for s in E]]=np.arange(len(E))
    keep=ids[codes]>=0
    X=U[keep]; I=ids[codes[keep]]
    assert len(X)==2**14 and list(np.bincount(I))==w
    Q=np.array([np.bincount(I,weights=kernel[pop[X^point(s)]],minlength=len(E))
                for s in O],dtype=np.int64)
    # Entries accumulated by bincount are integers of absolute value < 2^24.
    # For even signs 2v-1, oddness on O is Qv=(2048+Q1)/2 mod 2048.
    r=2048+Q.sum(axis=1)
    assert np.all(r%2==0)
    rhs=(r//2).astype(np.uint16)&2047
    QT=Q.T.astype(np.uint16)

    @lru_cache(None)
    def ways(j,i,t):
        B=bylayer[j]
        if t < 0 and j!=4: return 0
        if i==len(B): return int(t==0)
        return ways(j,i+1,t)+ways(j,i+1,t-(0 if j==4 else w[B[i]]))

    @lru_cache(None)
    def choices(j,t):
        B=bylayer[j]
        def gen(i,left,mask):
            if i==len(B):
                yield mask
                return
            if ways(j,i+1,left): yield from gen(i+1,left,mask)
            z=left-(0 if j==4 else w[B[i]])
            if ways(j,i+1,z): yield from gen(i+1,z,mask|(1<<i))
        masks=np.fromiter(gen(0,t,0),dtype=np.uint64,count=ways(j,0,t))
        bits=((masks[:,None]>>np.arange(len(B),dtype=np.uint64))&1).astype(np.uint16)
        return masks,(bits@QT[B])&2047

    def combos(side,arr):
        z=np.zeros((1,len(O)),dtype=np.uint16)
        for j in side:
            z=((z[:,None,:]+arr[j][1][None,:,:])&2047).reshape(-1,len(O))
        return z

    result=Counter()
    for k,N in valid:
        ts=[N[0],N[2],N[4],N[6],0]
        cnt=[ways(j,0,t) for j,t in enumerate(ts)]
        assert all(cnt)
        opts=[]
        for mask in range(16):
            A=[j for j in range(5) if mask>>j&1]
            B=[j for j in range(5) if not mask>>j&1]
            a,b=prod(cnt[j] for j in A),prod(cnt[j] for j in B)
            opts.append((max(a,b),a+b,A,B))
        mx,_,A,B=min(opts)
        if mx>CAP:
            result["over_cap"]+=1
            continue
        arr=[choices(j,t) for j,t in enumerate(ts)]
        left=combos(A,arr)
        right=(rhs[None,:]-combos(B,arr))&2047
        dtype=np.dtype((np.void,2*len(O)))
        left=left.view(dtype).ravel()
        right=right.view(dtype).ravel()
        _,i1,i2=np.intersect1d(left,right,return_indices=True)
        if not len(i1):
            result["excluded"]+=1
            continue
        bits=np.zeros(len(E),dtype=np.int64)
        for side,idx in ((A,int(i1[0])),(B,int(i2[0]))):
            for j in reversed(side):
                idx,u=divmod(idx,cnt[j])
                mask=int(arr[j][0][u])
                for a,i in enumerate(bylayer[j]): bits[i]=(mask>>a)&1
        fE=2*bits-1; raw=Q@fE
        assert np.all(abs(raw)==2048)
        f=np.zeros(65536,dtype=np.int64)
        for s,b in zip(E+O,list(fE)+list(raw//2048)):
            f[codes==code(s)]=b
            f[codes==code(tuple(a-u for a,u in zip(p,s)))]=-b
        H=f.copy()
        for i in range(16):
            V=H.reshape(-1,2,1<<i)
            a,b=V[:,0].copy(),V[:,1].copy()
            V[:,0],V[:,1]=a+b,a-b
        assert np.all(H[pop>7]==0) and H[0]==0 and 32*sum(H[1<<i] for i in range(16))==65536*k
        print("EXACT WALSH WITNESS",p,k,N,"positive even orbits",[s for s,b in zip(E,fE) if b==1],flush=True)
        return True
    print(p,"even reps",len(E),"layer-compatible",len(valid),dict(result),flush=True)

for p in sorted((p for p in partitions(16) if any(a%2 for a in p) and prod(a+1 for a in p)<=420),
                key=lambda p:(prod(a+1 for a in p),p)):
    if time.monotonic()-start>235:
        print("time cutoff before",p)
        break
    if check(p): break
```
