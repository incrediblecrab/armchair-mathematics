```python
import itertools as it, time
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v): return ix[min(u,v),max(u,v)]

aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
im = np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
lut = np.zeros((3,1024,120),np.uint32)
for j in range(3):
    for x in range(1,1024):
        b=x&-x
        lut[j,x]=lut[j,x^b]|im[10*j+b.bit_length()-1]
def orbit(x):
    return lut[0,x&1023]|lut[1,(x>>10)&1023]|lut[2,x>>20]

pair=[(1<<u)|(1<<v) for u,v in E]
ind=[sum(1<<m for m in range(4096) if m&q!=q) for q in pair]
cross=[sum(1<<m for m in range(4096) if (m&q).bit_count()==1) for q in pair]
stars=[tuple(sorted(edge(u,v) for v in G[u])) for u in range(12)]
sm=[sum(1<<e for e in ee) for ee in stars]
bits=np.array([1<<e for e in range(30)],np.uint32)
reps=np.array([0],np.uint32)
jobs=[]
for k in range(1,9):
    more=reps[:,None]|bits
    xs=np.unique(more[more!=reps[:,None]])
    xs=np.unique(np.concatenate([orbit(x[:,None].ravel()).min(axis=1)
                                 for x in np.array_split(xs,max(1,(len(xs)+1023)//1024))]))
    keep=[]
    for s in map(int,xs):
        if any((z&s).bit_count()>2 for z in sm): continue
        ii=cc=(1<<4096)-1
        comps=[]
        x=s
        while x:
            b=x&-x; x^=b; e=b.bit_length()-1
            ii&=ind[e]; cc&=cross[e]
            q=pair[e]
            merged=q
            for z in comps:
                if z&q: merged|=z
            comps=[z for z in comps if not z&q]+[merged]
        if not cc: continue
        keep.append(s)
        if k==8 and len(comps)>1 and ii.bit_count()!=567:
            jobs.append((ii.bit_count(),s,len(np.unique(orbit(s)))))
    reps=np.array(keep,np.uint32)
assert len(jobs)==7077-85
print("unresolved eight-unit disconnected orbits",len(jobs),
      "smallest strata",sorted(Counter(n for n,s,o in jobs).items())[:12],flush=True)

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

# Precompile the exact odd-girth CNF on every local unit pattern.
# Every odd core traversal of length <=7 is dominated by a private-path
# length budget summing to 7, with the same parity on each branch.
def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(1,n-k+2):
            for tail in compositions(n-i,k-1): yield (i,)+tail
lo=lambda e:2*e+1
hi=lambda e:2*e+2
def local(c):
    cm=sum(1<<e for e in c)
    tab={}
    lengths=list(compositions(7,len(c)))
    for k in range(1<<len(c)):
        S=sum(1<<e for i,e in enumerate(c) if k>>i&1)
        clauses=set()
        for L in lengths:
            cl=[]
            for e,l in zip(c,L):
                if S>>e&1:
                    if l%2==0: break
                elif l%2:
                    if l==1: break
                    if l==3: cl.append(-hi(e))
                    if l==5: cl.append(lo(e))
                else:
                    if l==2: cl.append(-lo(e))
                    if l==4: cl.append(hi(e))
            else: clauses.add(tuple(cl))
        tab[S]=tuple(clauses)
    return cm,tab
tables=[local(c) for c in cycles]
print("induced cycle census",sorted(Counter(map(len,cycles)).items()),flush=True)

P=[c for c in range(128) if c.bit_count()==3]
O=np.array([[(x&y).bit_count() for y in P] for x in P],np.int8)
walk=[np.eye(35,dtype=bool)]
for k in range(8): walk.append(walk[-1]@(O==0))
for p in range(1,5):
    assert np.array_equal(walk[2*p]&walk[9-2*p],(3-p<=O)&(O<=4-p))
possible=np.array([[sum(1<<i for i in range(35) if 3-p<=O[i,j]<=4-p)
                    for j in range(35)] for p in (1,2,3,4)],np.uint64)

nv=it.count(1)
inn=Solver(name="g4")
X=[[next(nv) for j in range(7)] for u in range(12)]
def le(xs,k,g=0):
    for J in it.combinations(xs,k+1):
        inn.add_clause(([-g] if g else [])+[-v for v in J])
for xs in X: le(xs,3); le([-v for v in xs],4)
guard={}; prefer={}
for e,(u,v) in enumerate(E):
    ov=[]
    for x,y in zip(X[u],X[v]):
        z=next(nv); ov.append(z)
        for cl in ([-z,x],[-z,y],[-x,-y,z]): inn.add_clause(cl)
    for p in range(1,5):
        g=guard[e,p]=next(nv)
        if p<3: le([-z for z in ov],4+p,g)
        if p>1: le(ov,4-p,g)
    for p,r in ((1,2),(3,1)):
        g=prefer[e,p]=next(nv)
        if p==1: le(ov,r,g)
        else: le([-z for z in ov],7-r,g)

triples=[tuple(J) for J in it.combinations(range(12),3)
         if all(not G.has_edge(u,v) for u,v in it.combinations(J,2))]
cores={J:[e for e,(u,v) in enumerate(E) if u not in J and v not in J] for J in triples}
neighbors=[tuple(E[e][0]^E[e][1]^v for e in stars[v]) for v in range(12)]
index={c:i for i,c in enumerate(P)}

@lru_cache(None)
def local_rows(pattern):
    d=[(4,) if t else (1,2,3) for t in pattern]
    a=np.array(list(it.product(*d)),np.int8)-1
    return tuple(a[:,j].copy() for j in range(5))

def run(s,deadline):
    U=[e for e in range(30) if not s>>e&1]
    es=[e for e in range(30) if s>>e&1]
    base=[[-lo(e),-hi(e)] for e in U]
    for mask,T in tables: base.extend(T[s&mask])
    J=min(triples,key=lambda J:(sum(e in U for e in cores[J]),J))
    core=[e for e in cores[J] if e in U]
    qpat=[tuple((s>>e)&1 for e in stars[u]) for u in J]
    rows=[local_rows(t) for t in qpat]
    varstars=[tuple(e for e in stars[u] if e in U) for u in J]
    u,v=E[es[0]]
    fixed=[x if j in rr else -x for w,rr in ((u,range(3)),(v,range(3,6)))
           for j,x in enumerate(X[w])]
    fail=[(-hi(e),lo(e),hi(e),-lo(e)) for e in range(30)]
    ids=it.count(61)
    with Solver(name="g4",bootstrap_with=base) as out:
        # Encode local extendibility directly as a reduced ternary
        # decision diagram. A true table entry must force its root.
        @lru_cache(None)
        def pred(ee,m):
            if m==0: return 0
            if m==(1<<(3**len(ee)))-1: return -1
            n=3**(len(ee)-1); a=(1<<n)-1
            ch=[pred(ee[1:],(m>>(n*j))&a) for j in range(3)]
            if ch[0]==ch[1]==ch[2]: return ch[0]
            g=next(ids)
            e=ee[0]
            for j,h in enumerate(ch):
                if h==0: continue
                pre=[-lo(e)] if j==0 else [-hi(e)] if j==2 else [lo(e),hi(e)]
                out.add_clause(pre+([] if h==-1 else [-h])+[g])
            return g

        nc=0
        while out.solve():
            if nc%32==0 and time.monotonic()>deadline:
                return "unfinished",nc
            mod=set(out.get_model())
            p=[4 if s>>e&1 else 1 if lo(e) in mod else 3 if hi(e) in mod else 2
               for e in range(30)]
            req=fixed+[guard[e,p[e]] for e in range(30)]
            pref=[prefer[e,p[e]] for e in core if p[e]!=2]
            inn.conf_budget(160)
            if not inn.solve_limited(assumptions=req+pref) and not inn.solve(assumptions=req):
                print("PRICE AT 7/3",s,"".join(map(str,p)),flush=True)
                return "price",nc
            vals=inn.get_model()
            col=[sum(1<<j for j,x in enumerate(xs) if vals[x-1]>0) for xs in X]
            ci=[index[c] for c in col]
            rs=[(col[u]&col[v]).bit_count() for u,v in E]
            assert all(3-p[e]<=rs[e]<=4-p[e] for e in range(30))
            cl=[fail[e][rs[e]] for e in core]
            for i,u in enumerate(J):
                ls=[possible[t,ci[v]] for t,v in zip(rows[i],neighbors[u])]
                good=(ls[0]&ls[1]&ls[2]&ls[3]&ls[4])!=0
                m=int.from_bytes(np.packbits(good,bitorder="little").tobytes(),"little")
                r=0
                for e in varstars[i]: r=3*r+p[e]-1
                assert (m>>r)&1
                g=pred(varstars[i],m)
                if g!=-1: cl.append(-g)
            out.add_clause(cl); nc+=1
        pred.cache_clear()
        return "all",nc

done=[]
for n,s,o in sorted(jobs):
    if time.monotonic()-start>248: break
    status,c=run(s,start+250)
    if status!="all":
        print("stopped",n,s,status,c,flush=True)
        break
    done.append((n,s,o,c))
    if len(done) in (1,10,100) or len(done)%500==0:
        print("done",len(done),"latest",done[-1],"elapsed",round(time.monotonic()-start,1),
              flush=True)
print("new exact-zero eight-unit orbits",len(done),"labeled skeletons",sum(r[2] for r in done),
      "projected coloring certificates",sum(r[3] for r in done),
      "by mask count",sorted(Counter(r[0] for r in done).items()),
      "last (masks,S)",done[-1][:2] if done else None)
```
