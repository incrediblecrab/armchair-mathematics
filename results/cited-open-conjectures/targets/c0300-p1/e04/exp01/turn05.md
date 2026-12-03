```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start = monotonic()

# Exhaust all polyhedral cubic caps through 18 vertices. Deleting the cap
# vertex gives exactly three degree-two terminals; every join is fully cubic.
def faces(R):
    done, out = set(), []
    for u in range(len(R)):
        for v in R[u]:
            if (u,v) in done:
                continue
            x,y = u,v
            f = []
            while (x,y) not in done:
                done.add((x,y))
                f.append((x,y))
                x,y = y,R[y][(R[y].index(x)+1)%3]
            assert (x,y)==(u,v)
            out.append(f)
    assert len(out)==2+len(R)//2
    return out

def rootcode(R,u,v,sign):
    order,anchor = [u],[v]
    ids = [-1]*len(R)
    ids[u]=0
    out=bytearray()
    for k,x in enumerate(order):
        a=R[x].index(anchor[k])
        for j in range(3):
            y=R[x][(a+sign*j)%3]
            if ids[y]<0:
                ids[y]=len(order)
                order.append(y)
                anchor.append(x)
            out.append(ids[y])
    assert len(order)==len(R)
    return bytes(out)

def canonical(R):
    fs=faces(R)
    L={e:len(f) for f in fs for e in f}
    sums=[sum(L[u,v] for v in R[u]) for u in range(len(R))]
    best=None
    roots=[]
    for u in range(len(R)):
        for v in R[u]:
            a,b=L[u,v],L[v,u]
            for sign,x,y in ((1,a,b),(-1,b,a)):
                tag=(x,y,sums[u]-a-b,sums[v]-a-b)
                if best is None or tag<best:
                    best,roots=tag,[]
                if tag==best:
                    roots.append((u,v,sign))
    return min(rootcode(R,*r) for r in roots)

def expand(R,e,f):
    u,v=e
    x,y=f
    s,t=len(R),len(R)+1
    Q=[list(row) for row in R]
    for a,b,w in ((u,v,s),(v,u,s),(x,y,t),(y,x,t)):
        Q[a][R[a].index(b)]=w
    Q.extend(((u,t,v),(x,s,y)))
    return tuple(map(tuple,Q))

_,emb=nx.check_planarity(nx.complete_graph(4))
R=tuple(tuple(emb.neighbors_cw_order(v)) for v in range(4))
levels={4:[R]}
expected={4:1,6:1,8:2,10:5,12:14,14:50,16:233,18:1249}
for n in range(6,19,2):
    nxt={}
    for R in levels[n-2]:
        for f in faces(R):
            for e,h in combinations(f,2):
                Q=expand(R,e,h)
                key=canonical(Q)
                if key not in nxt:
                    nxt[key]=Q
    assert len(nxt)==expected[n],(n,len(nxt))
    levels[n]=list(nxt.values())
print("complete cubic polyhedra by cap order",{n:len(rs) for n,rs in levels.items()},
      "generation seconds",round(monotonic()-start,1),flush=True)

def sat83(G):
    def var(v,c):
        return 1+8*v+c
    with Solver(name="g4") as s:
        for v in G:
            for C in combinations(range(8),6):
                s.add_clause([var(v,c) for c in C])
        for u,v in G.edges:
            for c in range(8):
                s.add_clause([-var(u,c),-var(v,c)])
        u,v=next(iter(G.edges))
        for x,C in ((u,range(3)),(v,range(3,6))):
            for c in range(8):
                s.add_clause([var(x,c) if c in C else -var(x,c)])
        s.conf_budget(30000)
        if s.solve_limited() is not True:
            return False
        pos=set(i for i in s.get_model() if i>0)
        triples=[{c for c in range(8) if var(x,c) in pos} for x in range(len(G))]
        assert min(map(len,triples))>=3 and all(not triples[u]&triples[v] for u,v in G.edges)
        return True

def safe(G,T):
    n=len(G)
    tb=sum(1<<v for v in T)
    cols=set()
    for C in nx.find_cliques(nx.complement(G)):
        I=sum(1<<v for v in C)
        top=I&tb
        sub=top
        while True:
            if sub!=tb:
                cols.add((I&~tb)|sub)
            if not sub:
                break
            sub=(sub-1)&top
    cols=sorted(cols)
    masks=[sum(1<<i for i,t in enumerate(T) if I>>t&1) for I in cols]
    inc=np.array([[I>>v&1 for I in cols] for v in range(n)],dtype=np.int8)
    pair=np.array([[int(m==k) for m in masks] for k in (3,5,6)],dtype=np.int8)
    interior=sorted(set(G)-set(T))
    A=np.vstack([np.ones(len(cols),dtype=np.int8),inc[list(T)]])
    B=np.vstack([-inc[interior],pair,pair.sum(axis=0)])
    a=np.array([8,3,3,3])
    b=np.array([-3]*len(interior)+[2,2,2,4])
    sol=linprog(np.zeros(len(cols)),A_eq=A,b_eq=a,A_ub=B,b_ub=b,method="highs-ds")
    if not sol.success:
        assert sol.status==2,sol.message
        return None
    js=np.flatnonzero(sol.x>0)
    for lim in (10000,10**7):
        z=[Fraction(float(sol.x[j])).limit_denominator(lim) for j in js]
        d=lcm(*(q.denominator for q in z))
        w=[q.numerator*(d//q.denominator) for q in z]
        if min(w)<0:
            continue
        cover=[0]*n
        h=[0]*8
        for j,k in zip(js,w):
            I=cols[j]
            assert all(not ((I>>u&1) and (I>>v&1)) for u,v in G.edges)
            h[masks[j]]+=k
            for v in G:
                cover[v]+=k*((I>>v)&1)
        if (min(cover)>=3*d and all(cover[t]==3*d for t in T) and sum(h)==8*d
            and h[7]==0 and max(h[k] for k in (3,5,6))<=2*d
            and sum(h[k] for k in (3,5,6))<=4*d):
            return d,tuple(h),[(cols[j],k) for j,k in zip(js,w) if k]
    return None

hist,stats=Counter(),Counter()
miss=[]
example=None
for n,rs in levels.items():
    roots_at_n=0
    for R in rs:
        G=nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from((u,v) for u in G for v in R[u])
        assert all(d==3 for _,d in G.degree()) and nx.check_planarity(G)[0]
        tri=[{u,v,w} for u in G for v in G[u] if u<v for w in G[v] if v<w and w in G[u]]
        eligible=set.intersection(*tri) if tri else set(G)
        seen=set()
        for v in sorted(eligible):
            key=min(rootcode(R,v,w,sign) for w in R[v] for sign in (-1,1))
            if key in seen:
                continue
            seen.add(key)
            order=sorted(set(G)-{v})
            idx={w:k for k,w in enumerate(order)}
            H=nx.Graph()
            H.add_nodes_from(range(n-1))
            H.add_edges_from((idx[x],idx[y]) for x,y in G.edges if v not in (x,y))
            T=tuple(sorted(idx[x] for x in G[v]))
            assert sorted(x for x in H if H.degree(x)==2)==list(T)
            assert not any(nx.triangles(H).values())
            adj=H.subgraph(T).number_of_edges()
            roots_at_n+=1
            ok=sat83(H)
            stats["SAT witness" if ok else "SAT not certified"]+=1
            cert=safe(H,T)
            if cert is None:
                miss.append((n,nx.to_graph6_bytes(H,header=False).strip().decode(),T,adj,ok))
                continue
            hist[n-1,adj]+=1
            d,h,w=cert
            rank=(n,adj,-len(w),-d)
            if example is None or rank>example[0]:
                example=(rank,nx.to_graph6_bytes(H,header=False).strip().decode(),
                         T,d,h,w)
    print("cap order",n,"eligible rooted orbits",roots_at_n,
          "elapsed",round(monotonic()-start,1),flush=True)
print("exact safe pieces by (piece order, terminal edges)",dict(sorted(hist.items())),
      "individual triple-colorings",dict(stats))
print("outside or unresolved (not counterexamples)",len(miss),miss[:35])
print("exact example (rank, graph6, terminals, d, mask numerators, vertex bitsets/multiplicities;"
      " probability denominator 8d)",example)
counts=Counter()
for i,k in enumerate(sorted(hist)):
    for q in sorted(hist)[i:]:
        a,b=hist[k],hist[q]
        z=6*(a*b if k!=q else a*(a+1)//2)
        counts["all"]+=z
        counts["beyond 20 cubic vertices"]+=z*(k[0]+q[0]>20)
        counts["adjacent terminals"]+=z*bool(k[1] or q[1])
        counts["adjacent on both sides"]+=z*bool(k[1] and q[1])
print("certified fully cubic joins by universal disjoint-mask coupling; not iso-deduped",
      dict(counts))
```
