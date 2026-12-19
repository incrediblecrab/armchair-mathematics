```python
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def build(edges):
    G=[0]*13
    def edge(i,j):
        G[i]|=1<<j
        G[j]|=1<<i
    for i,j in combinations(range(9),2):
        if i//3==j//3 or i%3==j%3: edge(i,j)
    for i,m in enumerate((161,266,84),10):
        edge(9,i)
        for j in bits(m): edge(j,i)
    for i,j in edges: edge(10+i,10+j)
    return G

def induced(G,k):
    F=(1<<len(G))-1
    def go(p,avail):
        if len(p)==k:
            if p[0]<p[-1]: yield p
            return
        x=p[-1]
        for y in bits(avail&G[x]): yield from go(p+(y,),avail&~G[x])
    for v in range(len(G)): yield from go((v,),F^(1<<v))

def tables(k,extra):
    ps=list(combinations(range(k),2)); out={}
    for p in permutations(range(6)):
        pos={v:i for i,v in enumerate(p)}
        def adj(i,j): return abs(pos[i]-pos[j])==1
        key=sum(1<<j for j,(a,b) in enumerate(ps) if adj(a,b))
        m=sum(1<<v for v in range(k) if adj(v,k))
        if extra==1:
            out.setdefault(key,set()).add(m)
        elif adj(k,k+1):
            z=sum(1<<v for v in range(k) if adj(v,k+1))
            out.setdefault(key,set()).add((m,z))
    return ps,out

t1=tables(5,1); t2=tables(4,2)
def rules(G,k,tab):
    ps,out=tab
    for c in combinations(range(len(G)),k):
        key=sum(1<<j for j,(i,v) in enumerate(ps) if G[c[i]]>>c[v]&1)
        if key in out:
            t=sum(1<<v for v in c)
            lift=[sum(1<<c[j] for j in bits(s)) for s in range(1<<k)]
            if k==5: yield t,{lift[s] for s in out[key]}
            else: yield t,{(lift[a],lift[b]) for a,b in out[key]}

def robust_board(G):
    n=len(G); F=(1<<n)-1
    rules1=list(rules(G,5,t1))
    types=[m for m in range(1,F+1) if not any((t&m) in bad for t,bad in rules1)]
    full=(1<<(n+len(types)))-1
    R=[m|(1<<i) for i,m in enumerate(G)]+[(full^F)|m for m in types]
    for i,m in enumerate(types,n):
        for j in bits(m): R[j]|=1<<i
    for t,bad in rules(G,4,t2):
        group={}
        for i,m in enumerate(types,n):
            v=m&t
            group[v]=group.get(v,0)|1<<i
        for a,b in bad:
            if b in group:
                for i in bits(group.get(a,0)): R[i]&=~group[b]
    assert all(r>>i&1 for i,r in enumerate(R))
    return R,types

def maximal(G):
    n=len(G); H=nx.Graph()
    for off in (0,n): H.add_edges_from(combinations(range(off,off+n),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    for c in nx.find_cliques(H):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if 0<A<B: yield A,B

def sweep(G,R,univ,ab):
    n=len(G); N=[m|1<<v for v,m in enumerate(G)]
    count=Counter(); ex={}
    memo={0:0}
    def reach(m):
        if m not in memo:
            if m.bit_count()<20:
                u=0
                for j in bits(m): u|=R[j]
            else: u=sum(1<<i for i,r in enumerate(R) if r&m)
            memo[m]=u
        return memo[m]
    for A,B in ab:
        d=0
        for v in bits(A|B): d|=R[v]
        if univ&~d: continue
        Q=univ&~(A|B)
        S=[Q&~R[x] for x in range(n)]
        ts={Q&~(R[a]|R[b]) for a in bits(A) for b in bits(B)}
        hist=[]
        while True:
            hist.append(sum(m.bit_count() for m in S))
            ok=[]
            for sy in S:
                u=Q
                for t in ts:
                    u &= reach(t&sy)
                    if not u: break
                ok.append(u)
            T=[]
            for x,s in enumerate(S):
                for y in bits(N[x]): s &= ok[y]
                T.append(s)
            if T==S: break
            S=T
        low=min((s&t).bit_count() for s in S for t in ts)
        high=max((s&t).bit_count() for s in S for t in ts)
        kind='lose' if low else ('mixed' if high else 'win')
        count[kind]+=1
        ex.setdefault(kind,(tuple(bits(A)),tuple(bits(B)),hist,low,high))
    return dict(count),ex

def free(G,k):
    n=len(G); F=(1<<n)-1
    N=[m|1<<i for i,m in enumerate(G)]
    W=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k; dims[i]=n
        W &= np.array([F^s for s in N],dtype=np.uint64).reshape(dims)
    ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    hist=[]
    while True:
        sizes=[int(s).bit_count() for s in W[ix]]
        hist.append((min(sizes),sum(sizes),sum(bool(z) for z in sizes)))
        R=np.zeros_like(W)
        for v,m in enumerate(N):
            R |= ((W>>np.uint64(v))&np.uint64(1))*np.uint64(m)
        for i in range(k):
            R=np.stack([np.bitwise_and.reduce(np.take(R,list(bits(m)),axis=i),axis=i)
                        for m in N],axis=i)
        T=W&R
        if np.array_equal(T,W): break
        W=T
    return hist

for edges in [[],[(0,1)],[(0,1),(0,2)],[(0,1),(0,2),(1,2)]]:
    G=build(edges); n=len(G); F=(1<<n)-1; star=15<<9
    print('rook attachment, edges',edges,'P5,P6',*[sum(1 for _ in induced(G,k)) for k in (5,6)],
          'unrestricted (min,states,nonempty)',[(k,free(G,k)) for k in (2,3)],flush=True)
    R,types=robust_board(G); ab=list(maximal(G))
    print('nonzero legal types',len(types),'missing root star',sum(not m&star for m in types),
          'allowed distinct type pairs',sum((r>>n).bit_count()-1 for r in R[n:])//2,flush=True)
    for label,univ in [('all nonzero',(1<<len(R))-1),
                       ('root dominated',F|sum(1<<i for i,m in enumerate(types,n) if m&star))]:
        print(label,sweep(G,R,univ,ab),flush=True)
```
