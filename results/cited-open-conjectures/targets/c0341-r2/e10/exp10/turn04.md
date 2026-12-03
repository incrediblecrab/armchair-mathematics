```python
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd
from functools import reduce
from time import monotonic
import networkx as nx

# Project the stable-set polytope onto terminal marginals and the sum of
# interior marginals on each odd thread. Its facets can price all repairs
# simultaneously, without solving billions of independent LPs.
def edge(a,b):
    return min(a,b),max(a,b)

def canonical(p):
    return min(tuple(a[i:]+a[:i]) for a in (p,p[::-1]) for i in range(len(p)))

faces=[]
for s in (0,1):
    ps=[list(range(38))]
    for i in (1,2,3):
        x=(-i+s)%38
        y=(x+9*i+1)%38
        p,=[p for p in ps if x in p and y in p]
        ps.remove(p)
        a,b=sorted((p.index(x),p.index(y)))
        ps.extend([p[a:b+1],p[b:]+p[:a+1]])
    faces.extend(ps if not s else [p[::-1] for p in ps])
faces.sort(key=canonical)
own=defaultdict(list)
for i,p in enumerate(faces):
    for j in range(len(p)):
        own[edge(p[j-1],p[j])].append(i)
D=nx.Graph()
for ed,(i,j) in sorted(own.items()):
    D.add_edge(i,j,primal=ed)

def coreof(pair):
    path=nx.shortest_path(D,*pair)
    neg={D[x][y]["primal"] for x,y in zip(path,path[1:])}
    H=nx.Graph()
    for x,y in own:
        for s in (0,1):
            H.add_edge(x+38*s,y+38*(s^((x,y) in neg)))
    core=sorted(v for v in H if H.degree(v)!=2)
    ix={v:i for i,v in enumerate(core)}
    direct=nx.relabel_nodes(H.subgraph(core),ix,copy=True)
    soft={}
    for u in core:
        for t in H[u]:
            if t in ix: continue
            p=[u,t]
            while p[-1] not in ix:
                p.append(next(x for x in H[p[-1]] if x!=p[-2]))
            if u<p[-1]:
                soft[edge(ix[u],ix[p[-1]])]=(len(p)-2)//2
    return direct,soft

def sub(m):
    s=m
    while True:
        yield s
        if not s: break
        s=(s-1)&m

def bitset(vals):
    b=bytearray((len(vals)+7)//8)
    for i,v in enumerate(vals):
        if v: b[i//8]|=1<<(i%8)
    return int.from_bytes(b,"little")

def project(pair,budget=60):
    start=monotonic()
    direct,soft=coreof(pair)
    n=len(direct)
    hard=[(1<<u)|(1<<v) for u,v in direct.edges]
    sm=sorted((1<<u)|(1<<v) for u,v in soft)
    a={((1<<u)|(1<<v)):q for (u,v),q in soft.items()}
    skeleton=direct.copy()
    skeleton.add_edges_from(soft)
    width,T=nx.approximation.treewidth_min_fill_in(skeleton)
    bags=[sum(1<<i for i in b) for b in T if not any(b<c for c in T)]
    def valid(m): return not any(m&h==h for h in hard)
    subsets=[sorted(s for s in sub(b) if valid(s)) for b in bags]
    mon=sorted(set().union(*subsets))
    assert mon[0]==0 and set(sm)<=set(mon)
    # A generating point for each complete direct-core independent set;
    # all overlap upper bounds d_j may also increase independently.
    states=[0]
    for v in range(n):
        nei=sum(1<<i for i in direct[v])
        states += [s|(1<<v) for s in states if not s&nei]
    N=len(states)
    rays=((1<<len(sm))-1)<<N
    full=(1<<(N+len(sm)))-1
    cols=mon+[-1-j for j in range(len(sm))]
    idx={m:i for i,m in enumerate(cols)}
    K=len(cols)
    rows={}
    def row(coeff):
        r=[0]*K
        for m,val in coeff.items(): r[idx[m]]=val
        return tuple(r)
    for b,subs in zip(bags,subsets):
        for s in subs:
            # Pr[the bag configuration is exactly s] >= 0 (Möbius inversion).
            r=row({t:(-1)**((t^s).bit_count()) for t in subs if t&s==s})
            rows[r]=full^bitset([(t&b)==s for t in states])
    for j,m in enumerate(sm):
        rows[row({-1-j:1,m:-1})]=full^(1<<(N+j))
    free={idx[m] for m in mon if m.bit_count()>1}
    def prune(R):
        # The projected polyhedron is full-dimensional (the moment columns
        # are independent on the down-set of stable sets, plus free rays).
        # A nonfacet's tight generators are contained in those of a facet.
        out={}
        masks=[]
        for r,z in sorted(R.items(),key=lambda x:-x[1].bit_count()):
            if any(z&h==z for h in masks): continue
            out[r]=z
            masks.append(z)
        return out
    rows=prune(rows)
    peak=len(rows)
    while free:
        if monotonic()-start>budget:
            print("budget reached",pair,"variables left",len(free),"rows",len(rows),flush=True)
            return
        def score(j):
            p=sum(r[j]>0 for r in rows)
            q=sum(r[j]<0 for r in rows)
            return (p*q-p-q,j)
        j=min(free,key=score)
        free.remove(j)
        pos=[(r,z) for r,z in rows.items() if r[j]>0]
        neg=[(r,z) for r,z in rows.items() if r[j]<0]
        out={r:z for r,z in rows.items() if not r[j]}
        for p,z in pos:
            for q,h in neg:
                t=z&h
                if not t: continue
                x,y=-q[j],p[j]
                g=gcd(x,y)
                x//=g
                y//=g
                r=tuple(x*u+y*v for u,v in zip(p,q))
                g=reduce(gcd,r,0)
                if g>1: r=tuple(u//g for u in r)
                if any(r): out[r]=t
        peak=max(peak,len(out))
        rows=prune(out)
    facets=[]
    for r in rows:
        w=[-r[idx[1<<v]] for v in range(n)]
        h=[r[idx[-1-j]] for j in range(len(sm))]
        if min(w+h)<0: continue
        if any(h[j]>min(w[i] for i in range(n) if m>>i&1) for j,m in enumerate(sm)):
            continue
        M=r[idx[0]]+sum(a[m]*c for m,c in zip(sm,h))
        W=sum(w)+sum(2*a[m]*c for m,c in zip(sm,h))
        if W and 11*(5*W-11*M)>=-W:
            facets.append((W,M,max(w+h)))
    print(pair,"treewidth/core states/peak rows/projected facets/competitive facets",
          width,N,peak,len(rows),len(facets),"competitive (W,M,max weight)",
          sorted(Counter(facets).items()),"seconds",round(monotonic()-start,2),flush=True)

for pair in [(0,1),(0,7),(2,3),(1,7)]:
    project(pair,55)
```
