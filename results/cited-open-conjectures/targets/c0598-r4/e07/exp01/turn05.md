```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def openmask(g):
    g=nx.convert_node_labels_to_integers(g)
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def pcount(G,k):
    full=(1<<len(G))-1
    def go(x,avail,left):
        z=G[x]&avail
        if left==1: return z.bit_count()
        return sum(go(y,avail&~G[x],left-1) for y in bits(z))
    return sum(go(x,full^(1<<x),k-1) for x in range(len(G)))//2

def maximal(G):
    n=len(G); H=nx.Graph()
    for off in (0,n):
        H.add_edges_from(combinations(range(off,off+n),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    for c in nx.find_cliques(H):
        A=tuple(sorted(v for v in c if v<n))
        B=tuple(sorted(v-n for v in c if v>=n))
        if not A or not B or A>B: continue
        d=0
        for v in A+B: d|=G[v]|1<<v
        if d==(1<<n)-1: yield A,B

def clone(G,t):
    block=(1<<t)-1
    return tuple(sum(block<<(t*j) for j in bits(m)) for m in G for _ in range(t))

def anchored(G,A,B):
    n=len(G); N=[m|1<<i for i,m in enumerate(G)]
    Q=((1<<n)-1)^sum(1<<v for v in A+B)
    targets={Q&~(N[a]|N[b]) for a in A for b in B}
    S=[Q&~m for m in N]
    cache={0:0}
    def reach(m):
        if m not in cache:
            cache[m]=reach(m&(m-1))|N[(m&-m).bit_length()-1]
        return cache[m]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in S))
        ok=[]
        for sy in S:
            u=Q
            for t in targets: u&=reach(sy&t)
            ok.append(u)
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]): s&=ok[y]
            T.append(s)
        if T==S: break
        S=T
    sizes=[(m&t).bit_count() for m in S for t in targets]
    return min(sizes),max(sizes),tuple(hist)

def free(G,k):
    n=len(G); assert n<=63
    F=(1<<n)-1; N=[m|1<<v for v,m in enumerate(G)]
    W=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k; dims[i]=n
        W&=np.array([F^s for s in N],dtype=np.uint64).reshape(dims)
    ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    h=[]
    while True:
        sizes=[int(s).bit_count() for s in W[ix]]
        h.append((min(sizes),sum(sizes),sum(bool(z) for z in sizes)))
        R=np.zeros_like(W)
        for v,m in enumerate(N):
            R |= ((W>>np.uint64(v))&np.uint64(1))*np.uint64(m)
        for i in range(k):
            R=np.stack([np.bitwise_and.reduce(np.take(R,list(bits(m)),axis=i),axis=i)
                        for m in N],axis=i)
        T=W&R
        if np.array_equal(T,W): return h
        W=T

def test(label,G,ts):
    p5=pcount(G,5); p6=pcount(G,6)
    if p6:
        print(label,'base P6 count',p6,flush=True)
        return
    ab=list(maximal(G))
    # A nonempty biclique in an independent blow-up cannot put a class
    # on both sides. A maximal one takes whole classes and projects to
    # a maximal biclique. P5 and P6 have no false-twin pair, so all
    # their copies project injectively, and every base copy has t**k lifts.
    for t in ts:
        H=clone(G,t)
        out=Counter(); ex={}
        for A,B in ab:
            a=tuple(t*i+j for i in A for j in range(t))
            b=tuple(t*i+j for i in B for j in range(t))
            lo,hi,h=anchored(H,a,b)
            cat='all lose' if lo else ('mixed' if hi else 'all win')
            out[cat]+=1
            ex.setdefault(cat,(A,B,lo,hi,h))
        print(label,'t',t,'P5,P6',p5*t**5,0,'bicliques',dict(out),'examples',ex,flush=True)
        if out['all lose'] and len(H)<=63:
            print('unrestricted (min safe starts,states,nonempty placements)',
                  [(k,free(H,k)) for k in (2,3)],flush=True)

def defined(labels,p):
    return tuple(sum(1<<j for j,y in enumerate(labels) if i!=j and p(x,y))
                 for i,x in enumerate(labels))

for q in (5,6,7):
    G=defined(list(combinations(range(q),2)),lambda x,y:not set(x)&set(y))
    test('KG(%d,2)'%q,G,(1,2,3))
G=defined(list(range(16)),lambda x,y:(x^y) in (1,2,4,8,15))
test('Clebsch',G,(1,2,3))
for q in (3,4):
    G=defined([(i,j) for i in range(q) for j in range(q)],
              lambda x,y: x[0]==y[0] or x[1]==y[1])
    test('rook %d'%q,G,(1,2,3))
for g in (nx.paley_graph(13),nx.hoffman_singleton_graph()):
    G=openmask(g)
    if len(G)>25:
        continue
    test(g.name,G,(1,2))
```
