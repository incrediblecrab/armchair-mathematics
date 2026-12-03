```python
from itertools import combinations as C, permutations
from collections import defaultdict, Counter
import numpy as np

def mask(S):
    return sum(1 << i for i in S)

def add(A,t):
    return [a | (((t >> i) & 1) << len(A)) for i,a in enumerate(A)] + [t]

def code(A,S):
    return sum(((A[i] >> j) & 1) << h for h,(i,j) in enumerate(C(S,2)))

bad = defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    a = [0]*6
    for i,j in zip(p,p[1:]):
        a[i] |= 1 << j
        a[j] |= 1 << i
    bad[code(a,range(5))].add(a[5]&31)
good = {h:np.array([j not in w for j in range(32)],bool) for h,w in bad.items()}

def filter1(A,T,subsets):
    for S in subsets:
        g = good.get(code(A,S))
        if g is None or not len(T):
            continue
        v = np.zeros(len(T),np.uint8)
        for k,i in enumerate(S):
            v |= (((T>>i)&1)<<k).astype(np.uint8)
        T = T[g[v]]
    return T

def short_dsets(A):
    k = len(A)
    full = (1<<k)-1
    out = []
    for size in range(1,6):
        for S in C(range(k),size):
            b = mask(S)
            d = b
            for i in S:
                d |= A[i]
            if d != full:
                continue
            r = 1 << S[0]
            while True:
                n = r
                for i in S:
                    if r & (1<<i):
                        n |= A[i] & b
                if n == r:
                    break
                r = n
            if r == b:
                out.append((S,b))
    return out

def closest(A,T):
    return min(((int(np.count_nonzero((T&b)==0)),len(S),S,b)
                for S,b in short_dsets(A)), default=None)

def path(A):
    def rec(seq,f):
        if len(seq)==6:
            return tuple(seq)
        v=seq[-1]
        z=A[v]&~f
        while z:
            b=z&-z
            ans=rec(seq+[b.bit_length()-1], f|A[v]|(1<<v))
            if ans is not None:
                return ans
            z^=b
    return next((p for v in range(len(A)) if (p:=rec([v],0)) is not None),None)

# P3 in a full representative selection, after excluding the four local
# motifs of turn 17, forces K_m minus one edge for m>=6. This inference
# does not rely on turn 9's elimination of atlas graph 207. Test the
# implication independently on every P6-core-compatible atlas graph.
import networkx as nx
atlas=nx.graph_atlas_g()
motifs=[atlas[i] for i in (15,16,29,46)]
def has(g,h):
    return any(nx.is_isomorphic(g.subgraph(S),h) for S in C(g,len(h)))
audit=Counter()
for g in atlas:
    if len(g) not in (6,7): continue
    if any(sorted(d for _,d in g.subgraph(S).degree()) in ([1,1,1,1],[1,1,2,2],[0,1,1,2])
           for S in C(g,4)): continue
    if any(has(g,h) for h in motifs): continue
    if has(g,nx.path_graph(3)):
        assert g.number_of_edges()==len(g)*(len(g)-1)//2-1
        audit[len(g),"noncluster"]+=1
    else:
        audit[len(g),"cluster"]+=1
print("independent atlas structural audit",dict(audit),flush=True)

def core(h):
    q=(1<<h)-1
    # The missing private edge is p0-p1.
    P=[(q^(1<<i)) & ~(1<<(1-i)) if i<2 else q^(1<<i) for i in range(h)]
    return [(q^(1<<i))|(1<<(i+h)) for i in range(h)] + [
        (1<<i)|(p<<h) for i,p in enumerate(P)
    ]

def witness_traces(A,h,larger):
    k=2*h; q=(1<<h)-1
    T=filter1(A,np.arange(1<<k,dtype=np.uint32),C(range(k),5))
    if not larger:
        return T[(T&q)!=0]
    # Choose another matched pair z,pz; for x missing the pinned Q,
    # choose z adjacent to x. pz comes from the same full transversal,
    # hence sees all pinned private vertices. Separately count x=z,pz.
    z=q
    pz=(q<<h)|(1<<k)
    B=add(add(A,z),pz)
    assert path(B) is None
    extended=np.concatenate([T | (v<<k) for v in range(4)])
    extended=extended[((extended&q)!=0)|((extended&(1<<k))!=0)]
    extended=filter1(B,extended,(S for S in C(range(k+2),5) if S[-1]>=k))
    return np.unique(np.concatenate((extended&((1<<k)-1),np.array([z,pz&((1<<k)-1)],np.uint32))))

for h in (4,5,6,7):
    A=core(h); k=2*h
    assert path(A) is None
    # For 4,5 pinned pairs, the application is only to full size >=6.
    for larger in ((True,) if h<6 else (False,True)):
        T=witness_traces(A,h,larger)
        best=closest(A,T)
        print("near-clique",h,"additional Q pair",larger,"one-point types",len(T),
              "best (uncovered,size,pins)",None if best is None else best[:3],flush=True)
        if best is None or best[0]>25: continue
        num,size,S,b=best
        if not num: continue
        # Pin a possible x missed by the best set. Every further vertex
        # y must have an admissible trace in the parent and introduce no
        # P6 with x. Reusing an outside type is allowed. No folds or
        # game assumptions are used anywhere in this two-level proof.
        for t in map(int,T[(T&b)==0]):
            B=add(A,t)
            assert path(B) is None
            V=np.concatenate((T,T|(1<<k)))
            V=filter1(B,V,(S+(k,) for S in C(range(k),4)))
            best2=closest(B,V)
            print("  uncovered",t,"child types",len(V),"best",
                  None if best2 is None else best2[:3],flush=True)
            if best2 is None or best2[0]!=0: continue
            _,_,S2,b2=best2
            # Verify without path templates, directly on every conceivable
            # inherited trace y that could miss the claimed connected set.
            count=0
            for u in map(int,T):
                for e in (0,1):
                    v=u|(e<<k)
                    if v&b2: continue
                    assert path(add(B,v)) is not None
                    count+=1
            print("  direct DFS exclusions for child certificate",count,flush=True)
```
