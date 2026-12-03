```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def build(a,b,s):
    q = 8
    A = tuple(range(q,q+len(a)))
    B = tuple(range(q+len(a),q+len(a)+len(b)))
    E = list(combinations(A,2))+list(combinations(B,2))
    g = [0]*(q+len(a)+len(b))
    def add(i,j):
        g[i] |= 1<<j
        g[j] |= 1<<i
    for i,j in combinations(range(q),2):
        if (i//2-j//2)%4 != 2:
            add(i,j)
    for i,t in zip(A+B,a+b):
        for j in bits(t):
            add(i,j)
    for i in A:
        for j in B:
            add(i,j)
    for k in bits(s):
        add(*E[k])
    return g,A,B

def paths(g,k):
    def dfs(v,av,left):
        nxt = g[v]&av
        if left==1:
            return nxt.bit_count()
        return sum(dfs(w,av & ~g[v],left-1) for w in bits(nxt))
    return sum(dfs(v,((1<<len(g))-1)^(1<<v),k-1) for v in range(len(g)))//2

def connected(g,S):
    seen = S & -S
    while True:
        t = seen
        for i in bits(seen):
            t |= g[i]&S
        if seen==t:
            return seen==S
        seen=t

def dom(g,conn):
    n=len(g)
    f=(1<<n)-1
    for k in range(1,n+1):
        for c in combinations(range(n),k):
            s=sum(1<<i for i in c)
            d=s
            for i in c:
                d |= g[i]
            if d==f and (not conn or connected(g,s)):
                return c

def holes(g,region):
    out=[]
    for k in (4,5,6):
        count=0
        for c in combinations(bits(region),k):
            s=sum(1<<i for i in c)
            if all((g[i]&s).bit_count()==2 for i in c) and connected(g,s):
                count+=1
        out.append(count)
    return tuple(out)

def solve(g,k,A=(),B=()):
    n=len(g)
    full=np.uint32((1<<n)-1)
    H=np.array([v|1<<i for i,v in enumerate(g)],dtype=np.uint32)
    adj=np.array([[int(H[i])>>j&1 for j in range(n)] for i in range(n)],dtype=bool)
    C=np.array([c for c in combinations_with_replacement(range(n),k)
                if (not A or any(i in A for i in c)) and
                   (not B or any(i in B for i in c))],dtype=np.intp)
    L=np.zeros((len(C),len(C)),dtype=bool)
    for p in permutations(range(k)):
        ok=np.ones_like(L)
        for i,j in enumerate(p):
            ok &= adj[C[:,i,None],C[None,:,j]]
        L |= ok
    assert np.all(L.diagonal()) and np.array_equal(L,L.T)
    W=full ^ np.bitwise_or.reduce(H[C],axis=1)
    hist=[]
    while True:
        sizes=[int(x).bit_count() for x in W]
        hist.append((sum(sizes),sum(bool(x) for x in sizes),min(sizes)))
        R=np.zeros_like(W)
        for i,h in enumerate(H):
            R |= np.where(W&h,np.uint32(1<<i),np.uint32(0))
        U=W & np.bitwise_and.reduce(np.where(L,R[None,:],full),axis=1)
        if np.array_equal(U,W):
            break
        W=U
    # Independent closure certificate on the surviving unordered states.
    challenges=0
    for i,rset in enumerate(W):
        for r in bits(int(rset)):
            assert all(int(H[r]) & int(W[j]) for j in L[i].nonzero()[0])
            challenges+=int(L[i].sum())
    return len(C),hist,challenges

templates=[((17,34),(68,136)),((1,18,34),(68,136)),((1,18,34),(4,72,136))]
for a,b in templates:
    nvar=sum(len(t)*(len(t)-1)//2 for t in (a,b))
    valid=[]
    for s in range(1<<nvar):
        g,A,B=build(a,b,s)
        if paths(g,6):
            continue
        valid.append(s)
        op,rh,ch=solve(g,3,A,B)
        print("traces,mask,n,P5,P6",a,b,s,len(g),paths(g,5),0,
              "restricted openings/history(states,covered,min)/closed challenges",
              op,rh,ch,flush=True)
        if rh[-1][1]!=op:
            continue
        # Both opposite-side guards and the third cop may stand anywhere
        # permitted at opening; no region restriction is imposed by the solver.
        hm=Counter(holes(g,255 & ~(g[i]|g[j])) for i in A for j in B)
        comp=[((1<<len(g))-1) ^ (v|1<<i) for i,v in enumerate(g)]
        unique=all(connected(comp,sum(1<<i for i in side)) for side in (A,B))
        print("  missed (C4,C5,C6) per pair",sorted(hm.items()),
              "unique join split of D",unique,"minimum dominating/connected",dom(g,False),dom(g,True),
              "unrestricted three",solve(g,3),"unrestricted two",solve(g,2),flush=True)
    print("template edge masks examined",1<<nvar,"all P6-free masks",valid,flush=True)
```
