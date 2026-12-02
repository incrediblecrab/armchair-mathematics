```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

rng = Random(413003)
clock = monotonic()
def andrasfai(m):
    n = 3*m-1
    return nx.Graph([(i,j) for i in range(n) for j in range(i+1,n)
                     if (j-i)%3 == 1])

def verify(G, p, w):
    a = [i for i in p for _ in range(w[i])]
    @lru_cache(None)
    def extend(i,j,side):
        if side == 0:
            return max((1+extend(t,j,1) for t in range(i+1,j)
                        if not G.has_edge(a[t],a[j])),default=0)
        return max((1+extend(i,t,0) for t in range(i+1,j)
                    if not G.has_edge(a[i],a[t])),default=0)
    return (sum(nx.triangles(G).values())//3,
            max(2+extend(i,j,0) for i,j in combinations(range(len(a)),2)
                if not G.has_edge(a[i],a[j])))

def dp_paths(G,p,w,ell):
    a = [i for i in p for _ in range(w[i])]
    n=len(a)
    M=[[not G.has_edge(i,j) for j in range(len(G))] for i in range(len(G))]
    L=[bytearray(n) for _ in a]
    R=[bytearray(n) for _ in a]
    col=[1]*n
    starts=[]
    best=1
    for i in range(n-2,-1,-1):
        row=1
        blue=M[a[i]]
        for j in range(i+1,n):
            if blue[a[j]]:
                x,y=col[j]+1,row+1
                L[i][j],R[i][j]=x,y
                col[j]=max(col[j],y)
                row=max(row,x)
                best=max(best,x)
                if x>=ell:
                    starts.append((i,j))
    def sample():
        i,j=rng.choice(starts)
        c=Counter([a[i],a[j]])
        mode=rng.randrange(5)
        for t in range(2,ell):
            if t%2==0:
                opts=[s for s in range(i+1,j) if R[s][j]>=ell-t+1]
                old=i
            else:
                opts=[s for s in range(j-1,i,-1) if L[i][s]>=ell-t+1]
                old=j
            if mode<=1:
                s=opts[0 if mode==0 else -1]
            elif mode==2:
                s=rng.choice([s for s in opts if a[s]==a[old]] or opts)
            elif mode==3:
                s=rng.choice([s for s in opts if a[s] in c] or opts)
            else:
                s=rng.choice(opts)
            c[a[s]]+=1
            if t%2==0: i=s
            else: j=s
        return c
    return best,sample

def run(name,G,n,ell,fixed,sec):
    b=len(G)
    began=monotonic()
    V=list(range(b))
    pairs=list(combinations(V,2))
    E=list(G.edges())
    assert sum(nx.triangles(G).values())==0
    P=IDPool()
    ge={(i,k):P.id(('ge',i,k)) for i in V for k in range(2,8)}
    cnf=[[-ge[i,k],ge[i,k-1]] for i in V for k in range(3,8)]
    def card(lits,bound,eq=False):
        if not eq and bound>=len(lits):
            return
        enc=CardEnc.equals if eq else CardEnc.atmost
        cnf.extend(enc(lits,bound,vpool=P,encoding=EncType.totalizer).clauses)
    card(list(ge.values()),n-b,True)
    for c in nx.find_cliques(nx.complement(G)):
        card([ge[i,h] for i in c for h in range(2,8)],ell-1-len(c))
    O={(i,j):P.id(('lt',i,j)) for i,j in pairs}
    def lt(i,j):
        return O[i,j] if i<j else -O[j,i]
    if fixed is None:
        for i,j,k in combinations(V,3):
            cnf.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
        autos=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        for i in V:
            orb=sorted({d[i] for d in autos}-{i})
            cnf.extend([[lt(i,j)] for j in orb])
            autos=[d for d in autos if d[i]==i]
    else:
        cnf.extend([[lt(i,j)] for i,j in combinations(fixed,2)])
    seen=set()
    models=interrupts=0
    best=10000
    bestcase=None
    status='budget'
    # A red pair of occupied blocks precludes the chosen vertex tuple iff
    # their rank intervals have a pair summing to ell+1 or ell+2.
    def cut(c,p):
        idx=[v for v in p if v in c]
        starts,ends={},{}
        s=0
        for v in idx:
            starts[v]=s+1
            s+=c[v]
            ends[v]=s
        assert s==ell
        weightlits=[-ge[i,h] for i,h in c.items() if h>1]
        orders=set()
        for u,v in E:
            if u not in c or v not in c:
                continue
            if ends[u]+ends[v]<=ell:
                terms=[(x,t) for x in (u,v) for t in idx if starts[t]>ends[x]]
                needed=ell
                def literal(x,t): return lt(x,t)
            else:
                assert starts[u]+starts[v]>=ell+3
                terms=[(x,t) for x in (u,v) for t in idx if ends[t]<starts[x]]
                needed=ell+1
                def literal(x,t): return lt(t,x)
            if fixed is not None:
                continue
            rng.shuffle(terms)
            terms.sort(key=lambda z:(literal(*z) not in orders,-c[z[1]]))
            for x,t in terms:
                orders.add(literal(x,t))
                needed-=c[t]
                if needed<=0:
                    break
            assert needed<=0
        # The linear-order axioms already imply the transitive closure.
        if orders:
            reach={x:set() for x in idx}
            for i,j in combinations(idx,2):
                if lt(i,j) in orders:
                    reach[i].add(j)
            for x in reversed(idx):
                for t in list(reach[x]):
                    reach[x]|=reach[t]
            orders={lt(i,j) for i in idx for j in reach[i]
                    if not any(j in reach[t] for t in reach[i] if t!=j)}
        return tuple(sorted(weightlits+[-t for t in orders]))

    with Glucose4(bootstrap_with=cnf) as S:
        while monotonic()-began<sec:
            S.conf_budget(180)
            ans=S.solve_limited()
            if ans is None:
                interrupts+=1
                continue
            if not ans:
                status='UNSAT'
                break
            pos={x for x in S.get_model() if x>0}
            w=[1+sum(ge[i,h] in pos for h in range(2,8)) for i in V]
            def before(i,j):
                return (O[i,j] in pos) if i<j else (O[j,i] not in pos)
            p=sorted(V,key=lambda j:sum(before(i,j) for i in V if i!=j))
            assert sum(w)==n and (fixed is None or list(fixed)==p)
            m,sample=dp_paths(G,p,w,ell)
            models+=1
            if m<best:
                best,bestcase=m,(p[:],w[:])
            if m<ell:
                assert verify(G,p,w)==(0,m)
                print('COUNTEREXAMPLE',name,'sizes',[w[i] for i in p],
                      'red_pairs_1_based',[(i+1,j+1) for i,j in combinations(V,2)
                                           if G.has_edge(p[i],p[j])],
                      'independent certificate',(0,m),flush=True)
                return True
            old=len(seen)
            for _ in range(45 if fixed is not None else 24):
                cl=cut(sample(),p)
                if cl not in seen:
                    assert not any((t>0 and t in pos) or (t<0 and -t not in pos) for t in cl)
                    seen.add(cl)
                    S.add_clause(cl)
            assert len(seen)>old
    if bestcase:
        assert verify(G,*bestcase)==(0,best)
    print('RESULT',name,'status',status,'weights always free','models',models,
          'cuts',len(seen),'conflict_interrupts',interrupts,'minimum_sampled',best,
          'seconds',round(monotonic()-began,2),flush=True)
    return False

ch=nx.chvatal_graph()
a=andrasfai(6)
# Graphs supplied in turn 2 are in graph6 format; choose an additional
# clique-feasible twelve-block template, not just the two named candidates.
other=nx.from_graph6_bytes(b'K?PAAA~o@}}?')
tests=[
    ('Chvatal native order',ch,48,20,list(range(12)),16),
    ('Andrasfai native order',a,68,28,list(range(17)),20),
    ('Andrasfai circular-clique order',a,68,28,[(3*i)%17 for i in range(17)],20),
    ('additional native order',other,48,20,list(range(12)),14),
    ('Chvatal ALL orders',ch,48,20,None,66),
    ('additional ALL orders',other,48,20,None,65),
    ('Andrasfai ALL orders',a,68,28,None,65),
]
for name,G,n,ell,p,t in tests:
    if run(name,G,n,ell,p,min(t,max(0,278-(monotonic()-clock)))):
        break
```
