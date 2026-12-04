```python
import itertools as it, time, math
from collections import Counter
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v): return ix[min(u,v),max(u,v)]

# Cover many disconnected skeletons at once: prescribe only a matching.
# All other edges may become units; impose the 5--8 and degree bounds.
def matchings(vs,left):
    if left==0:
        yield ()
        return
    if len(vs)<2*left: return
    u=min(vs)
    yield from matchings(vs-{u},left)
    for v in G[u]:
        if v in vs:
            for m in matchings(vs-{u,v},left-1):
                yield (edge(u,v),)+m

aut=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
image=np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
def representatives(k):
    seen=set(); ls=[]
    for es in matchings(set(G),k):
        s=sum(1<<e for e in es)
        if s in seen: continue
        orb=set(map(int,np.bitwise_or.reduce(image[list(es)],axis=0)))
        seen.update(orb); ls.append((min(orb),len(orb)))
    return sorted(ls)

cycles=[]
def dfs(P):
    u=P[-1]
    if len(P)>=3 and G.has_edge(u,P[0]):
        if P[1]<u:
            cycles.append(tuple(edge(v,w) for v,w in zip(P,P[1:]+P[:1])))
        return
    for v in G[u]:
        if v>P[0] and v not in P and not any(G.has_edge(v,w) for w in P[1:-1]):
            dfs(P+[v])
for u in G: dfs([u])
signed=[(tuple((e,1 if f>>j&1 else -1) for j,e in enumerate(C)),9*((f.bit_count()-1)//2))
        for C in cycles for f in range(1,1<<len(C)) if f.bit_count()%2]
P=[c for c in range(128) if c.bit_count()==3]
V=np.array([[(u&v).bit_count() for v in P] for u in P])
walk=[np.eye(35,dtype=bool)]
for _ in range(8): walk.append(walk[-1]@(V==0))
for p in range(1,5):
    assert np.array_equal(walk[2*p]&walk[9-2*p],(3-p<=V)&(V<=4-p))
neigh={c:tuple(d for d in P if not c&d) for c in P}

def solve(s,k,deadline):
    M=[e for e in range(30) if s>>e&1]
    D={e:(4,) if e in M else (1,2,3,4) for e in range(30)}
    R={}
    for terms,b in signed:
        r=[]
        for e,z in terms:
            if e in M: b-=4*z
            else: r.append((e,z))
        r=tuple(sorted(r))
        if sum(4 if z==1 else -1 for e,z in r)>b: R[r]=min(R.get(r,b),b)
    mate={}
    for e in M:
        u,v=E[e]; mate[u]=v; mate[v]=u

    # Free one endpoint of every matched pair. Each has only four
    # possible colors given its mate. Eliminate free vertices exactly,
    # including every edge between them; independence is not assumed.
    opts=[]
    for F in it.product(*(E[e] for e in M)):
        F=tuple(sorted(F))
        A=set(F)
        J={u:set(G[u])&A for u in F}
        fixcost=sum(u not in A and v not in A for u,v in E)
        order=[]; work=0
        while J:
            u=min(J,key=lambda u:(len(J[u]),u))
            nb=J.pop(u); work+=4**(1+len(nb))
            for v in nb: J[v]=(J[v]|nb)-{u,v}
            order.append(u)
        opts.append((fixcost,work,F,order))
    # Small fixed side and low induced width; no heuristic restriction
    # on which extensions may be used for a given template.
    _,work,F,order=min(opts,key=lambda x:(x[0]+math.log2(x[1])*0.8,x))
    F=set(F)
    FF=[e for e,(u,v) in enumerate(E) if u not in F and v not in F]
    with Solver(name="g4") as out,Solver(name="g4") as inn:
        ids=it.count(1)
        def new(): return next(ids)
        eq={(e,p):new() for e in D for p in range(1,5)}
        for e in D:
            out.add_clause([eq[e,p] for p in D[e]])
            for p,q in it.combinations(range(1,5),2): out.add_clause([-eq[e,p],-eq[e,q]])
        ge={}
        for e in D:
            for j in (2,3,4):
                g=ge[e,j]=new()
                for p in D[e]: out.add_clause([-eq[e,p],g if p>=j else -g])
        for r,b in R.items():
            for vs in it.product(range(1,5),repeat=len(r)):
                if sum(z*j for (e,z),j in zip(r,vs))!=b+1: continue
                out.add_clause([(-ge[e,j] if z==1 else ge[e,j+1]) for (e,z),j in zip(r,vs)
                                if (z==1 and j>1) or (z==-1 and j<4)])
        cap=CardEnc.atmost([eq[e,4] for e in D if e not in M],bound=8-k,
                           top_id=new(),encoding=1)
        for cl in cap.clauses: out.add_clause(cl)
        ids=it.count(cap.nv+1)
        for u in G:
            for vs in it.combinations(G[u],3):
                out.add_clause([-eq[edge(u,v),4] for v in vs])

        # An overlap gate is forced true whenever the profile allows it.
        # 0 = false, -1 = true. No SAT variable is ever used negated as
        # a Boolean gate input; forward implications therefore suffice.
        gate={}
        for e,ds in D.items():
            for r in range(4):
                ps=[p for p in ds if 3-p<=r<=4-p]
                if not ps: z=0
                elif len(ps)==len(ds): z=-1
                elif len(ps)==1: z=eq[e,ps[0]]
                else:
                    z=new()
                    for p in ps: out.add_clause([-eq[e,p],z])
                gate[e,r]=z

        nv=it.count(1)
        X=[[next(nv) for _ in range(7)] for u in range(12)]
        def le(xs,k,g=0):
            for sub in it.combinations(xs,k+1):
                inn.add_clause(([-g] if g else [])+[-v for v in sub])
        for xs in X: le(xs,3); le([-v for v in xs],4)
        u,v=E[M[0]]
        for j in range(7):
            inn.add_clause([X[u][j] if j<3 else -X[u][j]])
            inn.add_clause([X[v][j] if 3<=j<6 else -X[v][j]])
        gd={}
        for e,(u,v) in enumerate(E):
            if e in M:
                for x,y in zip(X[u],X[v]): inn.add_clause([-x,-y])
            else:
                ov=[]
                for x,y in zip(X[u],X[v]):
                    z=next(nv); ov.append(z)
                    for cl in ([-z,x],[-z,y],[-x,-y,z]): inn.add_clause(cl)
                for j in (1,2):
                    g=gd[e,"L",j]=next(nv); le([-z for z in ov],7-j,g)
                for j in (0,1,2):
                    g=gd[e,"H",j]=next(nv); le(ov,j,g)
        shared={}
        def combine(and_,ls):
            zero,one=(0,-1) if and_ else (-1,0)
            if zero in ls: return zero
            vs=tuple(sorted(set(ls)-{one}))
            if not vs: return one
            if len(vs)==1: return vs[0]
            key=(and_,vs)
            if key not in shared:
                g=shared[key]=new()
                if and_: out.add_clause([-v for v in vs]+[g])
                else:
                    for v in vs: out.add_clause([-v,g])
            return shared[key]

        def install(col):
            domains={u:neigh[col[mate[u]]] for u in F}
            factors=[]
            for e,(u,v) in enumerate(E):
                if e in M: continue
                K=tuple(w for w in (u,v) if w in F)
                if not K: continue
                tab={}
                for js in it.product(range(4),repeat=len(K)):
                    c=dict(zip(K,js))
                    x=domains[u][c[u]] if u in F else col[u]
                    y=domains[v][c[v]] if v in F else col[v]
                    tab[js]=gate[e,(x&y).bit_count()]
                factors.append((K,tab))
            for u in order:
                take=[(K,T) for K,T in factors if u in K]
                factors=[(K,T) for K,T in factors if u not in K]
                nb=tuple(sorted({w for K,T in take for w in K if w!=u}))
                table={}
                proj=[(tuple((nb+(u,)).index(w) for w in K),T) for K,T in take]
                for vals in it.product(range(4),repeat=len(nb)):
                    terms=[]
                    for q in range(4):
                        row=vals+(q,)
                        terms.append(combine(True,[T[tuple(row[j] for j in ii)] for ii,T in proj]))
                    table[vals]=combine(False,terms)
                factors.append((nb,table))
            assert all(not K for K,T in factors)
            needed=[T[()] for K,T in factors]+[gate[e,(col[E[e][0]]&col[E[e][1]]).bit_count()] for e in FF]
            assert 0 not in needed
            out.add_clause([-g for g in set(needed) if g!=-1])

        nc=0
        while time.monotonic()<deadline:
            out.conf_budget(8000)
            sat=out.solve_limited()
            if sat is None: continue
            if not sat: return "exact zero",nc,work
            mod=set(out.get_model())
            p=[next(j for j in D[e] if eq[e,j] in mod) for e in range(30)]
            assert 5<=p.count(4)<=8 and all(sum(z*p[e] for e,z in r)<=b for r,b in R.items())
            req=[]; pref=[]
            for e,j in enumerate(p):
                if e in M: continue
                if j<=2: req.append(gd[e,"L",3-j])
                if j>=2: req.append(gd[e,"H",4-j])
                if e in FF and j==1: pref.append(gd[e,"H",2])
                if e in FF and j==3: pref.append(gd[e,"L",1])
            inn.conf_budget(120)
            if not inn.solve_limited(assumptions=req+pref) and not inn.solve(assumptions=req):
                print("PRICE AT 7/3",s,"".join(map(str,p)),flush=True)
                return "price",nc,work
            mod=set(inn.get_model())
            col=[sum(1<<j for j,x in enumerate(xs) if x in mod) for xs in X]
            assert all(x.bit_count()==3 for x in col)
            assert all(3-p[e]<=(col[u]&col[v]).bit_count()<=4-p[e] for e,(u,v) in enumerate(E))
            install(col); nc+=1
        return "unfinished",nc,work

for k in (6,5):
    jobs=representatives(k)
    done=[]
    for s,o in jobs:
        if time.monotonic()-start>244: break
        t=time.monotonic()
        status,n,work=solve(s,k,min(start+250,t+(45 if k==6 else 55)))
        print("matching",k,s,"orbit",o,status,"templates",n,"DP work",work,
              "seconds",round(time.monotonic()-t,2),flush=True)
        if status=="exact zero": done.append(s)
        if status=="price": break
    print("matching superclass",k,"discharged representatives",done,"of",len(jobs),flush=True)
    if time.monotonic()-start>244: break
```
