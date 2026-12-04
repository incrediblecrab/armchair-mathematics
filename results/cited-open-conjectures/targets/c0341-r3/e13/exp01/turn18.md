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
bits = np.array([1<<e for e in range(30)], np.uint32)
aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
im = np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
lut = np.zeros((3,1024,120),np.uint32)
for j in range(3):
    for x in range(1,1024):
        b=x&-x
        lut[j,x]=lut[j,x^b]|im[10*j+b.bit_length()-1]
def orbit(x): return lut[0,x&1023]|lut[1,(x>>10)&1023]|lut[2,x>>20]

stars=[tuple(sorted(edge(u,v) for v in G[u])) for u in range(12)]
sm=[sum(1<<e for e in ee) for ee in stars]
pairs=[(1<<u)|(1<<v) for u,v in E]
inds=[sum(1<<m for m in range(4096) if m&q!=q) for q in pairs]
cross=[sum(1<<m for m in range(4096) if (m&q).bit_count()==1) for q in pairs]
def shape(s):
    comps=[]
    for e,q in enumerate(pairs):
        if s>>e&1:
            t=q
            for z in comps:
                if z&q: t|=z
            comps=[z for z in comps if not z&q]+[t]
    return len(comps),max((s&z).bit_count() for z in sm)

jobs={k:[] for k in (5,6,7)}
reps=np.array([0],np.uint32)
for k in range(1,8):
    more=reps[:,None]|bits
    xx=np.unique(more[more!=reps[:,None]])
    xx=np.unique(np.concatenate([orbit(x).min(axis=1) for x in np.array_split(xx,1+len(xx)//1024)]))
    keep=[]
    for s in map(int,xx):
        if any((z&s).bit_count()>2 for z in sm): continue
        ii=cc=(1<<4096)-1
        for e in range(30):
            if s>>e&1: ii&=inds[e]; cc&=cross[e]
        if not cc: continue
        keep.append(s)
        if k>=5 and shape(s)[0]>1 and ii.bit_count()!={5:972,6:729,7:648}[k]:
            jobs[k].append((ii.bit_count(),s,len(np.unique(orbit(s)))))
    reps=np.array(keep,np.uint32)
print("remaining disconnected-unbranched strata",[(k,len(jobs[k])) for k in (7,6,5)],flush=True)

cycles=[]
def dfs(P):
    u=P[-1]
    if len(P)>=3 and G.has_edge(u,P[0]):
        if P[1]<u:
            cycles.append(tuple(edge(v,w) for v,w in zip(P,P[1:]+P[:1])))
        return
    for v in G[u]:
        if v>P[0] and v not in P and not any(G.has_edge(v,w) for w in P[1:-1]): dfs(P+[v])
for u in G: dfs([u])
assert Counter(map(len,cycles))=={3:20,5:12,6:40}
def comps(n,k):
    if k==1: yield (n,)
    else:
        for i in range(1,n-k+2):
            for t in comps(n-i,k-1): yield (i,)+t
lo=lambda e:2*e+1
hi=lambda e:2*e+2
tables=[]
for c in cycles:
    tab={}
    lengths=list(comps(7,len(c)))
    for k in range(1<<len(c)):
        s=sum(1<<e for j,e in enumerate(c) if k>>j&1)
        clauses=set()
        for vals in lengths:
            cl=[]
            for e,l in zip(c,vals):
                if s>>e&1:
                    if not l%2: break
                elif l%2:
                    if l==1: break
                    if l==3: cl.append(-hi(e))
                    if l==5: cl.append(lo(e))
                else:
                    if l==2: cl.append(-lo(e))
                    if l==4: cl.append(hi(e))
            else: clauses.add(tuple(sorted(cl)))
        tab[s]=clauses
    tables.append((sum(1<<e for e in c),tab))
at=[[i for i,(m,T) in enumerate(tables) if m>>e&1] for e in range(30)]

P=[c for c in range(128) if c.bit_count()==3]
O=np.array([[(x&y).bit_count() for y in P] for x in P],np.int8)
walk=[np.eye(35,dtype=bool)]
for j in range(8): walk.append(walk[-1]@(O==0))
assert all(np.array_equal(walk[2*p]&walk[9-2*p],(3-p<=O)&(O<=4-p)) for p in range(1,5))
possible=np.array([[sum(1<<i for i in range(35) if 3-p<=O[i,j]<=4-p)
                    for j in range(35)] for p in (1,2,3,4)],np.uint64)
nv=it.count(1); inn=Solver(name="g4")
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

triples=[J for J in it.combinations(range(12),3)
         if all(not G.has_edge(u,v) for u,v in it.combinations(J,2))]
cores={J:[e for e,(u,v) in enumerate(E) if u not in J and v not in J] for J in triples}
neighbors=[tuple(E[e][0]^E[e][1]^v for e in stars[v]) for v in range(12)]
index={c:i for i,c in enumerate(P)}
@lru_cache(None)
def localrows(pat):
    d=[(4,) if t else (1,2,3) for t in pat]
    a=np.array(list(it.product(*d)),np.int8)-1
    return tuple(a[:,j].copy() for j in range(5))
def newclass(s):
    components,degree=shape(s)
    return components>1 or degree>=3

def run(s,deadline):
    U=[e for e in range(30) if not s>>e&1]
    old=set().union(*(T[s&m] for m,T in tables))
    base=[[-lo(e),-hi(e)] for e in U]+list(old)
    u,v=E[(s&-s).bit_length()-1]
    fixed=[x if j in rr else -x for w,rr in ((u,range(3)),(v,range(3,6)))
           for j,x in enumerate(X[w])]
    fail=[(-hi(e),lo(e),hi(e),-lo(e)) for e in range(30)]
    ids=it.count(61)
    nprimary=nsecondary=0
    with Solver(name="g4",bootstrap_with=base) as out:
        # g(C) may be true only if every literal of C is false.
        @lru_cache(None)
        def bad(C):
            if not C: return None
            if len(C)==1: return -C[0]
            g=next(ids)
            for x in C: out.add_clause([-g,-x])
            return g
        def addobligation(prefix,rows):
            if () in rows: return
            out.add_clause(prefix+[bad(r) for r in sorted(rows)])
        for e in U:
            z=s|1<<e
            # At p=3, a coloring of the promoted edge p=4 is ALSO a
            # coloring of p=3 (zero overlap is in both intervals).
            # Demand a violated clause of the promoted odd-girth CNF.
            if newclass(z):
                changed=set()
                for j in at[e]:
                    mask,tab=tables[j]
                    changed.update(tab[z&mask])
                addobligation([-hi(e)],changed-old)
            # Every vertex of the fixed-S eligible integer hull survives:
            # if p_e=2, p+1_e or p-1_e must be ineligible. Only a clause
            # containing -lo(e) or -hi(e) can newly fail under these moves.
            damaged=set()
            for row in old:
                if -lo(e) in row:
                    damaged.add(tuple(x for x in row if x!=-lo(e)))
                if -hi(e) in row:
                    damaged.add(tuple(x for x in row if x!=-hi(e)))
            addobligation([lo(e),hi(e)],damaged)

        js=sorted(triples,key=lambda J:(sum(e in U for e in cores[J]),J))
        J=js[0]
        core=[e for e in cores[J] if e in U]
        rows=[localrows(tuple((s>>e)&1 for e in stars[u])) for u in J]
        varstars=[tuple(e for e in stars[u] if e in U) for u in J]
        @lru_cache(None)
        def pred(ee,m):
            if not m: return 0
            if m==(1<<(3**len(ee)))-1: return -1
            n=3**(len(ee)-1); a=(1<<n)-1
            ch=[pred(ee[1:],(m>>(n*j))&a) for j in range(3)]
            if ch[0]==ch[1]==ch[2]: return ch[0]
            g=next(ids); e=ee[0]
            for j,h in enumerate(ch):
                if h==0: continue
                pre=[-lo(e)] if j==0 else [-hi(e)] if j==2 else [lo(e),hi(e)]
                out.add_clause(pre+([] if h==-1 else [-h])+[g])
            return g

        while out.solve():
            if nprimary%32==0 and time.monotonic()>deadline: return None,nprimary
            mod=set(out.get_model())
            p=[4 if s>>e&1 else 1 if lo(e) in mod else 3 if hi(e) in mod else 2
               for e in range(30)]
            req=fixed+[guard[e,p[e]] for e in range(30)]
            pref=[prefer[e,p[e]] for e in core if p[e]!=2]
            inn.conf_budget(160)
            if not inn.solve_limited(assumptions=req+pref) and not inn.solve(assumptions=req):
                print("PRICE AT 7/3",s,"".join(map(str,p)),flush=True)
                return "price",nprimary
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
            out.add_clause(cl)
            nprimary+=1
        bad.cache_clear(); pred.cache_clear()
        return "all",nprimary

# Descending size makes every eligible promotion an already-certified
# superclass: size eight was finished, and all branching sizes are done.
for k in (7,6,5):
    done=[]
    for n,s,o in sorted(jobs[k]):
        if time.monotonic()-start>248: break
        status,c=run(s,start+250)
        if status!="all":
            print("stopped",k,n,s,status,c,flush=True)
            break
        done.append((n,s,o,c))
        if len(done) in (1,100) or len(done)%1000==0:
            print("size",k,"done",len(done),"latest",done[-1],"elapsed",
                  round(time.monotonic()-start,1),flush=True)
    print("new exact zero",k,len(done),"of",len(jobs[k]),"labeled skeletons",
          sum(z[2] for z in done),"hull-cover regions",sum(z[3] for z in done),
          "last (masks,S)",done[-1][:2] if done else None,"strata",
          sorted(Counter(z[0] for z in done).items()),flush=True)
    if len(done)!=len(jobs[k]): break
```
