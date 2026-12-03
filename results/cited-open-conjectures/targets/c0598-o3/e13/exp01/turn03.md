```python
from itertools import combinations_with_replacement
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [a | (((m>>i)&1)<<len(A)) for i,a in enumerate(A)] + [m]

def path6(A,count=False):
    def dfs(v,avail,k):
        moves = A[v]&avail
        if k==1:
            return moves.bit_count()
        total=0
        for w in bits(moves):
            total+=dfs(w,avail&~A[v]&~(1<<w),k-1)
            if total and not count:
                break
        return total
    total=0
    for v in range(len(A)):
        total+=dfs(v,((1<<len(A))-1)^(1<<v),5)
        if total and not count:
            return True
    return total//2

def component(A,r,allowed):
    seen=front=(1<<r)&allowed
    while front:
        nb=0
        for v in bits(front):
            nb |= A[v]
        front=nb&allowed&~seen
        seen |= front
    return seen

def carriers(A):
    # Double each retained vertex into two nonadjacent twins.
    # A mobile cop entering a retained class leaves its other copy safe.
    # For every adjacent outside cop vertex, demand a safe neighboring class.
    allv=(1<<len(A))-1
    S=component(A,5,allv&~(6|A[1]|A[2]))
    while S & 32:
        bad=0
        for r in bits(S):
            for c in bits(A[r]&~S):
                if not A[r]&S&~A[c]:
                    bad |= 1<<r
                    break
        if not bad:
            return S
        S &= ~bad
    return 0

def check(A,S):
    B=A[:]
    for v in bits(S):
        B=add(B,B[v])
    n=len(B)
    whole=(1<<n)-1
    N=[a|1<<i for i,a in enumerate(B)]
    K=component(B,5,whole&~(N[1]|N[2]))
    L=component(B,5,K&~N[3])
    print("order/edges/P6/connected",n,sum(a.bit_count() for a in B)//2,
          path6(B,True),component(B,0,whole)==whole)
    print("K,L",list(bits(K)),list(bits(L)))

    @lru_cache(None)
    def dil(m):
        out=0
        for v in bits(m):
            out |= N[v]
        return out

    W=[K&~a for a in N]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D=[dil(m) for m in W]
        T=W[:]
        for c in range(n):
            for d in bits(N[c]):
                T[c] &= D[d]
        if W==T: break
        W=T
    Y=N[5]&W[4]
    print("guarded sizes",hist,"root",bool(W[3]&32),"3->4 fixed replies",list(bits(Y)))
    for y in bits(Y):
        print("  y",y,"subsequent z:replies",[(z,list(bits(N[y]&W[z])) for z in bits(L)])
    assert W[3]&32 and Y
    assert all(N[y]&W[z] for y in bits(Y) for z in bits(L))

    rows=np.array(N,dtype=np.uint64)
    V=np.uint64(whole)&~(rows[:,None,None]|rows[None,:,None]|rows[None,None,:])
    I=tuple(np.array(i) for i in zip(*combinations_with_replacement(range(n),3)))
    moves=[list(bits(m)) for m in N]
    hist=[]
    while True:
        hist.append(sum(int(x).bit_count() for x in V[I]))
        vals,inv=np.unique(V,return_inverse=True)
        D=np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
        for ax in range(3):
            M=D.swapaxes(0,ax)
            D=np.stack([np.bitwise_and.reduce(M[idx],axis=0) for idx in moves]).swapaxes(0,ax)
        T=V&D
        if np.array_equal(T,V): break
        V=T
    print("unrestricted triple sizes",hist,"openings with evasion",np.count_nonzero(V[I]),
          "/",len(I[0]),flush=True)

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    n=len(A)
    whole=(1<<n)-1
    pool=[m for m in range(1<<n) if not path6(add(A,m))]
    def qualifies(H):
        S=carriers(H)
        return S if S and component(H,0,(1<<len(H))-1)==(1<<len(H))-1 else 0
    wins=[]
    for m in pool:
        H=add(A,m)
        S=qualifies(H)
        if S: wins.append((m,S))
    print(name,"connected one-new-pin carrier templates",len(wins))
    if wins:
        m,S=min(wins,key=lambda item:(item[1].bit_count(),item[0].bit_count(),item[0]))
        H=add(A,m)
        print("append",m,"then double",list(bits(S)))
        check(H,S)
        continue
    # In the even core pin 8 is outside K and sees 5 and every old
    # K-neighbor of 5. One added carrier must see 5 but miss 1,2,8.
    first=[m for m in pool if m&32 and not m&(6|256)] if name=="even" else pool
    total=0
    best=None
    for m in first:
        H=add(A,m)
        for t in pool:
            if t in first and t<m: continue
            if not (m|t)&(1<<(n-1)): continue
            for edge in [0,1]:
                u=t|(edge<<n)
                J=add(H,u)
                S=qualifies(J)
                if not S or path6(J): continue
                total+=1
                key=(S.bit_count(),m.bit_count()+u.bit_count(),m,u)
                if best is None or key<best[0]:
                    best=key,J,S
    print(name,"connected two-new-pin carrier templates",total,flush=True)
    if best:
        key,H,S=best
        print("append",key[-2:],"then double",list(bits(S)))
        check(H,S)
```
