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

def append(G,m):
    b=1<<len(G)
    return tuple(s|(b if m>>i&1 else 0) for i,s in enumerate(G))+(m,)

def paths(G,k,first=False):
    full=(1<<len(G))-1
    def visit(x,avail,left):
        z=G[x]&avail
        if left==1: return z.bit_count()
        nxt=avail&~G[x]
        count=0
        for y in bits(z):
            count+=visit(y,nxt,left-1)
            if first and count: break
        return count
    s=0
    for v in range(len(G)):
        s+=visit(v,full^(1<<v),k-1)
        if first and s: return True
    return False if first else s//2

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
    sizes=[(m&t).bit_count() for m in S for a in A for b in B for t in (Q&~(N[a]|N[b]),)]
    return min(sizes),max(sizes),tuple(hist),sum(bool(s) for s in sizes),len(sizes)

def maximal(G):
    n=len(G); H=nx.Graph()
    for off in (0,n): H.add_edges_from(combinations(range(off,off+n),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    for c in nx.find_cliques(H):
        A=tuple(sorted(v for v in c if v<n))
        B=tuple(sorted(v-n for v in c if v>=n))
        if not A or not B or A>B: continue
        dom=0
        for v in A+B: dom|=G[v]|1<<v
        if dom==(1<<n)-1: yield A,B

def free(G,k):
    n=len(G); F=(1<<n)-1; N=[m|1<<v for v,m in enumerate(G)]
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

def graph(labels,edge):
    return tuple(sum(1<<j for j,y in enumerate(labels) if i!=j and edge(x,y))
                 for i,x in enumerate(labels))

def tryfamily(label,G,M,orbitedges=None):
    n=len(G); p=len(M)
    base=append(G,0)
    count=Counter(); ex={}
    if orbitedges is None:
        es=list(combinations(range(p),2))
        orbitedges=([e for j,e in enumerate(es) if s>>j&1] for s in range(1<<len(es)))
    for edges in orbitedges:
        edges=set(tuple(sorted(e)) for e in edges)
        H=base
        for i,m in enumerate(M):
            H=append(H,m | (1<<n) | sum(1<<(n+1+j) for j in range(i) if (j,i) in edges))
            if paths(H,6,True): break
        else:
            count['P6free']+=1
            A=(n,); B=tuple(range(n+1,len(H)))
            mn,mx,h,ne,total=anchored(H,A,B)
            count['root survives']+=bool(mx)
            if mx:
                outcomes=Counter(); alt=None
                for a,b in maximal(H):
                    lo,hi,hh,nn,tt=anchored(H,a,b)
                    outcomes['loss' if lo else ('mixed' if hi else 'win')]+=1
                    if lo==0 and alt is None: alt=(a,b,hh)
                hard=not (outcomes['win']+outcomes['mixed'])
                count['no winning biclique']+=hard
                if hard not in ex:
                    ex[hard]=(sorted(edges), (mn,mx,h,ne,total),dict(outcomes),alt,
                              paths(H,5),[(k,free(H,k)) for k in (1,2,3)])
        count['tested']+=1
    print(label,dict(count),'examples',ex,flush=True)

atlas=nx.graph_atlas_g()
for q in (4,5,6):
    labels=[(a,i) for a in range(2) for i in range(q)]
    G=graph(labels,lambda x,y:x[0]!=y[0] and x[1]!=y[1])
    tryfamily('crown '+str(q),G,[(1<<i)|(1<<(i+q)) for i in range(q)],
              (g.edges() for g in atlas if len(g)==q))
labels=list(combinations(range(5),2))
P=graph(labels,lambda x,y:not set(x)&set(y))
stars=[sum(1<<j for j,t in enumerate(labels) if i in t) for i in range(5)]
for z in [4,5]:
    tryfamily('Petersen '+str(z)+' stars',P,stars[:z],(g.edges() for g in atlas if len(g)==z))
labels=[(i,j) for i in range(3) for j in range(3)]
R=graph(labels,lambda x,y:x[0]==y[0] or x[1]==y[1])
rows=[sum(1<<j for j,t in enumerate(labels) if t[d]==i) for d in (0,1) for i in range(3)]
for z in (3,4,5):
    tryfamily('rook '+str(z)+' lines',R,rows[:z])
```
