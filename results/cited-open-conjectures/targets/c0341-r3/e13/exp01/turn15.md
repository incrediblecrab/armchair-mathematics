```python
import itertools as it, time
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v): return ix[min(u,v),max(u,v)]

# Use ALL induced cycles, including for residuals with zero-length paths.
cy = []
def visit(P):
    u = P[-1]
    if len(P)>=3 and G.has_edge(u,P[0]):
        if P[1]<u:
            cy.append(tuple(edge(v,w) for v,w in zip(P,P[1:]+P[:1])))
        return
    for v in G[u]:
        if v>P[0] and v not in P and not any(G.has_edge(v,w) for w in P[1:-1]):
            visit(P+[v])
for u in G: visit([u])
rows = []
for C in cy:
    for f in range(1,1<<len(C)):
        if f.bit_count()%2:
            rows.append((tuple(sorted((e,1 if f>>j&1 else -1) for j,e in enumerate(C))),
                         (f.bit_count()-1)//2))
L = np.zeros((len(rows),30),np.int16)
h = np.array([n for r,n in rows],np.int16)
for i,(r,n) in enumerate(rows):
    for e,z in r: L[i,e]=z
cuts = np.array([[(m>>u^m>>v)&1 for u,v in E] for m in range(2048)],np.int16)
# Index of a cut is its terminal-side mask (terminal 11 on side 0).
LC = L @ cuts.T
assert np.max(LC-2*h[:,None])==0
print("induced cycles",sorted(Counter(map(len,cy)).items()),
      "signed rows",len(rows),"cut vectors",len(cuts),flush=True)

# Exact fixed-S joint search, now with cut and midpoint pruning. Work
# on unbranched five-unit orbits NOT in the completed matching stratum.
aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
im = np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
pair = [(1<<u)|(1<<v) for u,v in E]
ind = [sum(1<<m for m in range(4096) if m&z!=z) for z in pair]
pool = []
for es in it.combinations(range(30),5):
    one=two=three=0
    for e in es:
        three |= two&pair[e]; two |= one&pair[e]; one |= pair[e]
    if three or not two: continue
    s=sum(1<<e for e in es)
    orb=np.bitwise_or.reduce(im[list(es)],axis=0)
    if s!=int(orb.min()): continue
    H=nx.Graph([E[e] for e in es])
    if not nx.is_bipartite(H) or nx.is_connected(H): continue
    masks=(1<<4096)-1
    for e in es: masks &= ind[e]
    pool.append((masks.bit_count(),s,len(np.unique(orb))))
assert len(pool)==863-18
print("new five-unit strata",sorted(Counter(r[0] for r in pool).items()),flush=True)

def setup(s):
    es=[e for e in range(30) if s>>e&1]
    U=[e for e in range(30) if not s>>e&1]
    D={e:(1,2,3) for e in U}
    fixed=4*L[:,es].sum(axis=1)
    rr=[tuple((e,z) for e,z in r if e in D) for r,n in rows]
    rhs=9*h-fixed
    mx=L[:,U].clip(0,1).sum(axis=1)*3+L[:,U].clip(-1,0).sum(axis=1)
    R={}
    for i in np.flatnonzero(mx>rhs):
        r=rr[i]; R[r]=min(R.get(r,int(rhs[i])),int(rhs[i]))
    while True:
        old=D.copy()
        for r,b in R.items():
            low=sum(min(z*p for p in D[e]) for e,z in r)
            if low>b: return None
            for e,z in r:
                other=low-min(z*p for p in D[e])
                D[e]=tuple(j for j in D[e] if other+z*j<=b)
        if old==D: break
    mx=L[:,U].clip(0,1)@np.array([max(D[e]) for e in U])+L[:,U].clip(-1,0)@np.array([min(D[e]) for e in U])
    sel=np.all(cuts[:,es],axis=1)
    ids=np.flatnonzero(sel)
    bounds=7*h[:,None]+LC[:,ids]-fixed[:,None]
    return U,D,R,rr,rhs,mx,ids,bounds

# Discover a collection of colorings of the k=2 residuals rather than
# accepting their colorability on the strength of the research log.
# A common cut pair consumes one of the three colors at each terminal.
# On the remaining five colors, distance 2-overlap lies in [q-1,q].
pair5=list(it.combinations(range(5),2))
P5=[sum(1<<i for i in a) for a in pair5]
A5=np.array([[(x&y).bit_count() for y in P5] for x in P5])
K=A5==0
W=[np.eye(10,dtype=bool)]
for _ in range(7): W.append(W[-1]@K)
assert all(np.array_equal(W[2*q]&W[7-2*q],(2-q<=A5)&(A5<=3-q))
           for q in range(4))

def checker(s,deadline):
    data=setup(s)
    if data is None: return "empty",0,0,0
    U,D,R,rr,rhs,mx,ids,bounds=data
    with Solver(name="g4") as out, Solver(name="g4") as inn:
        lo=lambda e:2*e+1
        hi=lambda e:2*e+2
        seq=it.count(61)
        for e in U:
            out.add_clause([-lo(e),-hi(e)])
            if 1 not in D[e]: out.add_clause([-lo(e)])
            if 2 not in D[e]: out.add_clause([lo(e),hi(e)])
            if 3 not in D[e]: out.add_clause([-hi(e)])
        @lru_cache(None)
        def upper(r,b): # literal implies r.p<=b; 0=false, None=true
            low=sum(min(z*p for p in D[e]) for e,z in r)
            high=sum(max(z*p for p in D[e]) for e,z in r)
            if high<=b: return None
            if low>b: return 0
            g=next(seq)
            for vals in it.product(*(D[e] for e,z in r)):
                if sum(z*j for (e,z),j in zip(r,vals))!=b+1: continue
                cl=[-g]
                for (e,z),j in zip(r,vals):
                    if z==1 and j>min(D[e]): cl.append(lo(e) if j==2 else -hi(e))
                    if z==-1 and j<max(D[e]): cl.append(hi(e) if j==2 else -lo(e))
                out.add_clause(cl)
            return g
        def disj(ls):
            if None not in ls: out.add_clause([g for g in ls if g])
        for r,b in R.items(): disj([upper(r,b)])
        # Only count profiles surviving exact one-coordinate midpoint tests.
        for e in U:
            if len(D[e])!=3: continue
            ls=[lo(e),hi(e)]
            for r,b in R.items():
                if any(i==e for i,z in r):
                    ls.append(upper(tuple((i,-z) for i,z in r),-b))
            disj(ls)
        # Symbolic residual predicate: if an originally eligible profile
        # fails this cut, at least one strictly stronger residual row fails.
        usedcuts=set()
        def excut(j):
            ls=[]
            bs=bounds[:,j]
            grouped={}
            for i in np.flatnonzero((bs<rhs)&(bs<mx)):
                r=rr[i]; b=int(bs[i])
                grouped[r]=min(grouped.get(r,b),b)
            for r,b in grouped.items():
                ls.append(upper(tuple((e,-z) for e,z in r),-b-1))
            disj(ls)
        nv=it.count(1)
        X=[[next(nv) for _ in range(7)] for _ in range(12)]
        def le(xs,k,g=0):
            for sub in it.combinations(xs,k+1):
                inn.add_clause(([-g] if g else [])+[-i for i in sub])
        for xs in X:
            le(xs,3); le([-i for i in xs],4)
        u,v=E[(s&-s).bit_length()-1]
        for j in range(7):
            inn.add_clause([X[u][j] if j<3 else -X[u][j]])
            inn.add_clause([X[v][j] if 3<=j<6 else -X[v][j]])
        gd={}
        for e,(u,v) in enumerate(E):
            if e not in D:
                for x,y in zip(X[u],X[v]): inn.add_clause([-x,-y])
            else:
                ov=[]
                for x,y in zip(X[u],X[v]):
                    z=next(nv); ov.append(z)
                    for cl in ([-z,x],[-z,y],[-x,-y,z]): inn.add_clause(cl)
                for k in (1,2):
                    g=gd[e,"L",k]=next(nv); le([-z for z in ov],7-k,g)
                    g=gd[e,"H",k]=next(nv); le(ov,k,g)
        nc=0
        while out.solve():
            if time.monotonic()>deadline: return "unfinished",nc,len(usedcuts),len(ids)
            M=set(out.get_model())
            p=np.array([4 if e not in D else 1 if lo(e) in M else 3 if hi(e) in M else 2
                        for e in range(30)],np.int16)
            assert np.all(L@p<=9*h)
            ok=np.flatnonzero(np.all((L@p)[:,None]<=7*h[:,None]+LC[:,ids],axis=0))
            if len(ok):
                # The residual subfamilies here are CONDITIONAL exclusions
                # until the complete k=2-with-zero-label assertion is checked.
                for j in ok:
                    assert int(j) not in usedcuts
                    usedcuts.add(int(j)); excut(int(j))
                continue
            req=[]; pref=[]
            for e in U:
                j=int(p[e])
                if j<3: req.append(gd[e,"L",3-j])
                if j>1: req.append(gd[e,"H",4-j])
                if j==1: pref.append(gd[e,"H",2])
                if j==3: pref.append(gd[e,"L",1])
            inn.conf_budget(180)
            if not inn.solve_limited(assumptions=req+pref) and not inn.solve(assumptions=req):
                print("PRICE AT 7/3",s,"".join(map(str,p)),flush=True)
                return "price",nc,len(usedcuts),len(ids)
            M=set(inn.get_model())
            xs=[sum(1<<i for i,v in enumerate(vs) if v in M) for vs in X]
            rs=[(xs[u]&xs[v]).bit_count() for u,v in E]
            assert all(x.bit_count()==3 for x in xs) and all(3-p[e]<=r<=4-p[e] for e,r in enumerate(rs))
            out.add_clause([(-hi(e),lo(e),hi(e),-lo(e))[rs[e]] for e in U])
            nc+=1
        upper.cache_clear()
        return "all irreducibles",nc,len(usedcuts),len(ids)

done=[]
for n,s,o in sorted(pool):
    if time.monotonic()-start>248: break
    result=checker(s,start+250)
    if result[0] not in ("all irreducibles","empty"):
        print("stopped",n,s,result,flush=True); break
    done.append((n,s,o,*result[1:]))
    if len(done)<=4 or len(done)%50==0:
        print("completed",len(done),"latest (masks,S,orbit,color boxes,used cuts,possible cuts)",
              done[-1],"seconds",round(time.monotonic()-start,1),flush=True)
print("new five-unit disconnected orbits with all non-cut-reducible hull vertices certified",
      len(done),"of",len(pool),"labeled skeletons",sum(v[2] for v in done),
      "exact color boxes",sum(v[3] for v in done),"last (mask count,S)",
      done[-1][:2] if done else None,"by mask count",sorted(Counter(v[0] for v in done).items()))
```
