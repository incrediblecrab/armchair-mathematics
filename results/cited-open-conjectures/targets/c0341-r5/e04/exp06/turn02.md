```python
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
import networkx as nx

# Find the worst fractional optimum in the same seam family. A checked law
# covers every graph whose paths it accepts, not only the graph that produced it.
start = monotonic()
seed = [(0,0,3,1),(0,0,6,3),(1,3,9,3)]
def crosses(a,b,c,d):
    return a<c<b<d or c<a<d<b
P, pages = {}, {}
for a,b in combinations(range(12),2):
    if b-a in (1,11):
        continue
    sides = [s for s in range(2) if all(s!=t or not crosses(a,b,c,d)
                                        for t,c,d,L in seed)]
    for L in (1,2,3):
        if sides and not any((a,b,L)==(c,d,K) for _,c,d,K in seed):
            p=len(P)+1
            P[p]=(a,b,L)
            pages[p]=sides
adj=[[] for _ in range(12)]
def edge(a,b,L,p):
    adj[a].append((b,L,p)); adj[b].append((a,L,p))
for a in range(12):
    edge(a,(a+1)%12,1,0)
for _,a,b,L in seed:
    edge(a,b,L,0)
for p,(a,b,L) in P.items():
    edge(a,b,L,p)
conf=set()
def walk(r,u,seen,t,ids):
    for v,L,p in adj[u]:
        z=t+L
        if v==r and ids and z in (3,5):
            conf.add(frozenset(i for i in (*ids,p) if i))
        elif z<=4 and v>r and not (seen>>v&1):
            walk(r,v,seen|1<<v,z,(*ids,p))
for r in range(12):
    walk(r,r,1<<r,0,())
assert frozenset() not in conf
live=[p for p in P if frozenset([p]) not in conf]
pairs={tuple(sorted(c)) for c in conf if len(c)==2 and c<=set(live)}
assert len(live)==58 and len(pairs)==52 and all(
    not c<=set(live) or any(t in pairs for t in combinations(sorted(c),2))
    for c in conf)
cnf=[[-p,-q] for p,q in sorted(pairs)]
pv={}
top=len(P)
for p in live:
    row=[]
    for s in pages[p]:
        top+=1; pv[p,s]=top; row.append(top); cnf.append([-top,p])
    cnf.append([-p,*row])
    if len(row)==2:
        cnf.append([-row[0],-row[1]])
for p,q in combinations(live,2):
    if crosses(*P[p][:2],*P[q][:2]):
        for s in set(pages[p])&set(pages[q]):
            cnf.append([-pv[p,s],-pv[q,s]])
solver=Solver(name="g4",bootstrap_with=cnf)

states=[m for m in range(4096) if not m & ((m<<1 & 4095)|m>>11)]
V=np.array([[(m>>i)&1 for m in states] for i in range(12)],dtype=int)
H={(i,j):V[i]*V[j] for i,j in combinations(range(12),2)}
def exact(x):
    return F(float(x)).limit_denominator(10**6)
def integerize(xs):
    d=lcm(*(x.denominator for x in xs))
    return d,[int(d*x) for x in xs]

def optimize(paths):
    direct=[(a,b) for a,b,L in paths if L==1]
    sub=[(a,b,L) for a,b,L in paths if L!=1]
    keep=np.array([not any((m>>a)&(m>>b)&1 for a,b in direct) for m in states])
    B=np.array([1+(1 if L==2 else -1)*H[a,b] for a,b,L in sub])
    rhs=np.array([3 if L==2 else 2 for a,b,L in sub])
    ans=linprog(np.ones(sum(keep)),A_ub=-B[:,keep],b_ub=-rhs,
                A_eq=V[:,keep],b_eq=np.ones(12),bounds=(0,None),method="highs-ds")
    assert ans.success
    masses=[exact(x) for x in ans.x]
    d,vals=integerize(masses)
    x=np.zeros(len(states),dtype=object)
    x[keep]=vals
    total=sum(vals)
    assert min(vals)>=0 and all(z==d for z in V@x) and all(B@x>=d*rhs)
    # Convert the interface dual into vertex weights. On a two-edge path
    # the internal optimum is 1-u-v+uv; on a three-edge path it is 1-uv.
    q=[exact(z) for z in ans.eqlin.marginals]
    y=[-exact(z) for z in ans.ineqlin.marginals]
    assert min(y)>=0
    for (a,b,L),v in zip(sub,y):
        if L==2:
            q[a]+=v; q[b]+=v
    _,w=integerize([max(z,F(0)) for z in q]+y)
    W=sum(w[:12])+sum((L-1)*v for (_,_,L),v in zip(sub,w[12:]))
    A=max(sum(w[i] for i in range(12) if m>>i&1)+
          sum(v*(int(not (m>>a&1 or m>>b&1)) if L==2 else
                 1-((m>>a)&(m>>b)&1)) for (a,b,L),v in zip(sub,w[12:]))
          for m,k in zip(states,keep) if k)
    r=F(total,d)
    assert F(W,A)==r
    joint={e:int(h@x) for e,h in H.items()}
    bad=tuple(p for p in live if not accepts(joint[P[p][:2]],P[p][2],total,d))
    return r,bad,(w[:12],list(zip(sub,w[12:])),W,A)

def accepts(h,L,total,d):
    return (h==0,total+h>=3*d,total-h>=2*d)[L-1]

used=set()
def add(bad):
    if bad not in used:
        used.add(bad)
        solver.add_clause(list(bad))
def intervals(a,b):
    # Translation and reflection fix the start at 0 and the first step <= a/2.
    # Only the seed is pruned here; all accepted extra constraints are checked.
    overlap=[max(0,b-min(i,a-i)) for i in range(a)]
    near=[i for i in range(a) if overlap[i]==0]
    byend=[[] for _ in range(12)]
    for _,i,j,L in seed:
        byend[j].append((i,L))
    profiles=set()
    def rec(xs):
        j=len(xs)
        if j==12:
            if overlap[xs[-1]]: return
            profiles.add(tuple(p for p in live if not accepts(
                overlap[(xs[P[p][0]]-xs[P[p][1]])%a],P[p][2],a,b)))
            return
        for s in near:
            if j==1 and 2*s>a: continue
            v=(xs[-1]+s)%a
            if all(accepts(overlap[(v-xs[i])%a],L,a,b) for i,L in byend[j]):
                rec(xs+[v])
    rec([0])
    mins=[]
    for p in sorted(profiles,key=lambda p:(len(p),p)):
        t=frozenset(p)
        if not any(z<=t for z in mins):
            mins.append(t); add(tuple(sorted(t)))
    print("interval ratio",F(a,b),"minimal profiles",len(mins),flush=True)

best=F(7,3)  # 0--3, the rim arc 3--6, and the length-three path 6--0.
intervals(7,3)
done12=False
hist=Counter()
for it in range(15000):
    if monotonic()-start>215:
        print("cover incomplete at",it,"best certified lower bound",best,flush=True)
        break
    solver.set_phases(live)
    if not solver.solve():
        print("COVER COMPLETE: exact worst ratio",best,"verified LPs",it,
              "profile clauses",len(used),flush=True)
        break
    model=set(solver.get_model())
    extra=[(s,*P[p]) for p in live if p in model for s in pages[p] if pv[p,s] in model]
    paths=[(a,b,L) for _,a,b,L in seed+extra]
    r,bad,cert=optimize(paths)
    assert bad not in used and all(p not in model for p in bad)
    hist[r]+=1
    if r>best or it==0:
        best=max(best,r)
        G=nx.cycle_graph(12)
        for a,b,L in paths:
            u=a
            for _ in range(L-1):
                v=len(G); G.add_edge(u,v); u=v
            G.add_edge(u,b)
        assert nx.check_planarity(G)[0]
        D=nx.Graph()
        for u,v in G.edges:
            for j in (0,1): D.add_edge((u,j),(v,1-j))
        og=min(nx.shortest_path_length(D,(u,0),(u,1)) for u in G)
        assert og==7
        print("record",r,"iteration",it,"n",len(G),"odd girth",og,
              "extra paths",extra,"certificate (rim, internal-per-path, W,A)",cert,
              flush=True)
    add(bad)
    if best>=F(12,5) and not done12:
        intervals(12,5); done12=True
else:
    print("iteration limit; best lower bound",best)
print("exact LP optima",sorted((str(k),v) for k,v in hist.items()),flush=True)
solver.delete()
```
