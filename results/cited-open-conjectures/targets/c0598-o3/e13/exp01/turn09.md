```python
from itertools import combinations
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [a | (((m>>i)&1)<<len(A)) for i,a in enumerate(A)] + [m]

def component(A,r,mask):
    seen = front = mask & (1<<r)
    while front:
        nb = 0
        for v in bits(front):
            nb |= A[v]
        front = nb & mask & ~seen
        seen |= front
    return seen

def masks(A):
    n = len(A)
    pool = np.arange(1<<n,dtype=np.int32)
    keep = np.ones(1<<n,dtype=bool)
    for vs in combinations(range(n),5):
        S = sum(1<<v for v in vs)
        if any((A[v]&S).bit_count()>2 for v in vs):
            continue
        cc = component(A,vs[0],S)
        rest = S^cc
        if rest and component(A,next(bits(rest)),rest)!=rest:
            continue
        e = [v for v in bits(cc) if (A[v]&cc).bit_count()<2]
        f = [v for v in bits(rest) if (A[v]&rest).bit_count()<2]
        patterns = [(1<<i)|(1<<j) for i in e for j in f] if rest else [1<<i for i in e]
        if patterns:
            tr = pool&S
            for pat in patterns:
                keep &= tr!=pat
    return list(map(int,pool[keep]))

@lru_cache(None)
def bad4(edges):
    A = [0]*4
    for bit,(i,j) in enumerate(combinations(range(4),2)):
        if edges>>bit&1:
            A[i] |= 1<<j
            A[j] |= 1<<i
    out=[]
    for a in range(16):
        for b in range(16):
            H = add(add(A,a),16|b)
            if sorted(m.bit_count() for m in H)==[1,1,2,2,2,2] and component(H,0,63)==63:
                out.append((a,b))
    return out

def relax(H):
    n=len(H)
    whole=(1<<n)-1
    safe=whole&~(6|H[1]|H[2])
    fresh=[m for m in masks(H) if not m&6]
    k=len(fresh)
    # A fresh-fresh edge is possible exactly when neither individual trace
    # nor the pair together with any four pins induces a P6.
    adj=[(1<<k)-1]*k
    for vs in combinations(range(n),4):
        code=sum(((H[i]>>j)&1)<<u for u,(i,j) in enumerate(combinations(vs,2)))
        bans=bad4(code)
        if not bans:
            continue
        lookup=[0]*16
        for j,m in enumerate(fresh):
            pat=sum(((m>>v)&1)<<u for u,v in enumerate(vs))
            lookup[pat] |= 1<<j
        forbidden=[0]*16
        for a,b in bans:
            forbidden[a] |= lookup[b]
        for a,fs in enumerate(forbidden):
            if fs:
                for j in bits(lookup[a]):
                    adj[j] &= ~fs
    closed=[a|(1<<i) for i,a in enumerate(H)]
    R=[(a&safe) | sum(1<<(n+j) for j,m in enumerate(fresh) if m>>i&1)
       for i,a in enumerate(closed)]
    R += [(m&safe) | ((a | (1<<j))<<n) for j,(m,a) in enumerate(zip(fresh,adj))]
    def dil(m):
        out=0
        for i in bits(m):
            out |= R[i]
        return out
    W=[(safe&~closed[c]) | sum(1<<(n+j) for j,m in enumerate(fresh) if not m>>c&1)
       for c in range(n)]
    death={}
    step=0
    while True:
        D=list(map(dil,W))
        T=W[:]
        for c in range(n):
            for d in bits(closed[c]):
                lost=T[c]&~D[d]
                for r in bits(lost & whole):
                    death[c,r]=(step+1,d)
                T[c] &= D[d]
        if W==T: break
        W=T
        step+=1
    return W,death

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    b=len(A)
    ys=[m for m in masks(A) if m&62==40]
    old=list(bits(A[5] & ~((1<<4)|A[4]|6|A[1]|A[2])))
    W,death=relax(A)
    print(name,"existing 3->4 replies (v,relaxed survival)",[(r,bool(W[4]&(1<<r))) for r in old])
    lost=[]; retained=[]
    for y in ys:
        H=add(A,y)
        W,death=relax(H)
        if W[4]&(1<<b):
            assert W[3]&32
            retained.append(y)
        else:
            lost.append((y,death[4,b]))
    print("order-unbounded eliminations (trace,(round,cop move destination))",lost)
    print("unresolved by pinned-mobile relaxation",retained,flush=True)
```
