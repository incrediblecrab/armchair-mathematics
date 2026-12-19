```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from collections import Counter
import networkx as nx
import time

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def edges(n,E):
    g=[0]*n
    for v,w in E:
        g[v]|=1<<w
        g[w]|=1<<v
    return tuple(g)

def p6(g):
    def walk(v,free,depth):
        if depth==6:return 1
        return sum(walk(w,free&~g[v]&~(1<<w),depth+1) for w in bits(free&g[v]))
    f=(1<<len(g))-1
    return sum(walk(v,f^(1<<v),1) for v in range(len(g)))//2

def double(g):
    return edges(2*len(g),[(2*i+a,2*j+b) for i in range(len(g)) for j in bits(g[i])
                           if i<j for a,b in product(range(2),repeat=2)])

def splits(Q,g):
    for s in (1,2):
        for A in cc(Q,s):
            B=tuple(w for w in Q if w not in A)
            if s==2 and A>B:continue
            if all(g[v]>>w&1 for v,w in product(A,B)):yield A,B

def private(g,Q):
    f=(1<<len(g))-1
    cells=[0]*16
    for v in range(len(g)):
        if v not in Q:cells[sum((g[v]>>w&1)<<j for j,w in enumerate(Q))]|=1<<v
    if cells[0]:return False
    V=[cells[1<<i] for i in range(4)]
    return all(any(all(j==i or g[v]&V[j] for j in range(4)) for v in bits(V[i]))
               for i in range(4))

def game(g,Q=None,split=None):
    n=len(g)
    step=[b|(1<<i) for i,b in enumerate(g)]
    if Q is None:
        C=list(cr(range(n),3))
    else:
        pairs=list(product(*split)) if split else list(cc(Q,2))
        C=sorted({tuple(sorted((a,b,c))) for a,b in pairs for c in range(n)}
                 |set(cc(Q,3)))
    ix={c:i for i,c in enumerate(C)}
    if Q is None:
        # The full product of cop moves factors into three one-cop moves.
        import numpy as np
        assert n<=64
        F=(1<<n)-1
        ix3=np.array([ix[tuple(sorted(t))] for t in product(range(n),repeat=3)],
                     dtype=np.int32).reshape(n,n,n)
        t=np.array([F&~(step[a]|step[b]|step[c]) for a,b,c in C],dtype=np.uint64)
        I,J,K=zip(*C)
        counts=[]
        while True:
            counts.append(sum(int(z).bit_count() for z in t))
            z,inv=np.unique(t,return_inverse=True)
            def dil(b):
                a=0
                for v in bits(int(b)):a|=step[v]
                return a
            dt=np.array([dil(b) for b in z],dtype=np.uint64)[inv][ix3]
            for a in range(3):
                dt=np.stack([np.bitwise_and.reduce(np.take(dt,list(bits(b)),axis=a),axis=a)
                             for b in step],axis=a)
            u=t&dt[I,J,K]
            if np.array_equal(u,t):return counts,sum(bool(b) for b in t),len(C)
            t=u
    N=[list(bits(b)) for b in step]
    mv=[]
    for a,b,c in C:
        mv.append([ix[d] for d in {tuple(sorted(t)) for t in product(N[a],N[b],N[c])} if d in ix])
    F=(1<<n)-1
    T=[F&~(step[a]|step[b]|step[c]) for a,b,c in C]
    counts=[]
    while True:
        counts.append(sum(b.bit_count() for b in T))
        if not any(T):return counts,0,len(C)
        dil={}
        for b in set(T):
            z=0
            for v in bits(b):z|=step[v]
            dil[b]=z
        D=[dil[b] for b in T]
        U=[]
        for b,J in zip(T,mv):
            for j in J:
                b&=D[j]
                if not b:break
            U.append(b)
        if U==T:return counts,sum(bool(b) for b in T),len(C)
        T=U

def testbase(name,g,qs,stat):
    G=double(g)
    for Qb in qs:
        Q=tuple(2*i for i in Qb)
        spl=list(splits(Q,G))
        if not spl or not private(G,Q):continue
        stat["marked Q"]+=1
        # The strongest restricted policy allows every pair of distinct Q
        # anchors. The weaker policy allows the advertised split plus all
        # vacancy triples, including transfers through a same-shore triple.
        anypair=game(G,Q)
        cases=[("any pair",None,anypair)] if anypair[1] else []
        if not cases:
            for sp in spl:
                if set(cc(Q,2))==set(product(*sp)):continue
                ans=game(G,Q,sp)
                if ans[1]:cases.append(("split",sp,ans));break
        if cases:
            stat["restricted obstruction"]+=1
            if stat["restricted obstruction"]<=2:
                print("OBSTRUCTION",name,"base adjacency masks",g,"Q",Q,
                      "policy/results",cases,"P6 count",p6(G),
                      "unrestricted three",game(G),flush=True)
            return True
    return False

start=time.monotonic()
for n in (6,7,8):
    pairs=list(cc(range(n),2))
    g=edges(len(pairs),[(i,j) for i,j in cc(range(len(pairs)),2)
                        if set(pairs[i]).isdisjoint(pairs[j])])
    seen=set()
    qs=[]
    for Q in cc(range(len(g)),4):
        # Four 2-subsets up to a ground-set permutation and reorder of Q.
        if not list(splits(Q,g)):continue
        k=min(tuple(sorted(sum((a in pairs[q])<<j for j,q in enumerate(p)) for a in range(n)))
              for p in permutations(Q))
        if k not in seen:seen.add(k);qs.append(Q)
    stat=Counter()
    testbase(("KG",n,2),g,qs,stat)
    print("KG",n,stat,flush=True)

g=edges(16,[(i,j) for i,j in cc(range(16),2) if i^j in (1,2,4,8,15)])
stat=Counter()
testbase("Clebsch",g,[(0,)+s for s in cc(range(1,16),3)],stat)
print("Clebsch",stat,flush=True)

stat=Counter()
bases=0
for h in nx.graph_atlas_g():
    n=len(h)
    if n<4 or not nx.is_connected(h):continue
    g=edges(n,h.edges())
    if p6(g):continue
    bases+=1
    testbase(("atlas",h.name),g,cc(range(n),4),stat)
    if time.monotonic()-start>235 or stat["restricted obstruction"]>=2:break
print("atlas bases visited",bases,stat,"seconds",round(time.monotonic()-start,1))
```
