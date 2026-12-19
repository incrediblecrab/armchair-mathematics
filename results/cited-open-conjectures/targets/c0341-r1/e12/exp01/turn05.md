```python
from itertools import combinations, product, combinations_with_replacement
from functools import cache
from time import monotonic
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def v(r,i): return 9*r+i%9
X=nx.Graph()
for i in range(9):
    u,w,m=v(0,i),v(0,i+1),v(1,i)
    for Q,r in ((36,2),(37,3)):
        p,q=v(r,i),v(r,i+1)
        for t in ((u,m,p),(w,q,m),(Q,p,q),(m,q,p)):
            nx.add_cycle(X,t)
E=sorted(tuple(sorted(e)) for e in X.edges())
eid={e:j for j,e in enumerate(E)}
A=[sum(1<<j for j in X[i]) for i in range(38)]
ALL=(1<<38)-1
def bits(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
P=[]
for h,d,s in product(range(9),[1,-1],range(2)):
    perm=[v(r^s if r>=2 else r,h+d*i-(r==1 and d==-1))
          for r in range(4) for i in range(9)]+[36+s,37-s]
    P.append([eid[tuple(sorted((perm[u],perm[w])))] for u,w in E])
rep=sorted({min(p[j] for p in P) for j in range(108)})
C={l:[] for l in (3,5,7)}
def dfs(path,b):
    u=path[-1]
    if len(path) in C and path[1]<u and A[u]>>path[0]&1:
        C[len(path)].append(tuple(eid[min(i,j),max(i,j)]
                            for i,j in zip(path,path[1:]+path[:1])))
    if len(path)<7:
        for i in bits(A[u]&~b&(-2<<path[0])):
            dfs(path+[i],b|1<<i)
for i in range(38): dfs([i],1<<i)
assert [len(z) for z in C.values()]==[72,252,2088]

@cache
def mis(m):
    if not m: return 0
    u=min(bits(m),key=lambda j:(A[j]&m).bit_count())
    return 1+max(mis(m&~(A[j]|1<<j)) for j in bits((A[u]&m)|1<<u))
assert mis(ALL)==13
end=[1<<u|1<<w for u,w in E]
closed=[A[u]|A[w]|b for b,(u,w) in zip(end,E)]
# Enumerate all inclusion-minimal IS cuts with at most four edge literals.
# U is the set of endpoints; isolated vertices of the witness must lie
# outside N[U]. The largest witness inducing exactly F has |U|+alpha(X-N[U]).
cuts={a:set() for a in range(13,17)}
start=monotonic()
for n in range(1,5):
    totals=Counter()
    for j in rep:
        stabilizer=[p for p in P if p[j]==j]
        for tail in combinations(range(j+1,108),n-1):
            if tail and min(min(p[k] for k in tail) for p in stabilizer)<tail[0]:
                continue
            F=(j,)+tail
            U=end[j]
            nb=closed[j]
            for k in tail:
                U|=end[k]
                nb|=closed[k]
            if sum((A[i]&U).bit_count() for i in bits(U))!=2*n: continue
            top=min(16,U.bit_count()+mis(ALL&~nb)-1)
            if top<13: continue
            orb=None
            for a in range(max(13,U.bit_count()-1),top+1):
                if F in cuts[a]: continue
                if any(c in cuts[a] for r in range(1,n) for c in combinations(F,r)):
                    continue
                if orb is None:
                    orb={tuple(sorted(p[k] for k in F)) for p in P}
                cuts[a].update(orb)
                totals[a]+=len(orb)
    print("cut size",n,"new clauses by alpha",dict(totals),
          "elapsed",round(monotonic()-start,1),flush=True)

def run(a,secs):
    R=113-7*a
    s=Solver(name="cadical195")
    pool=IDPool(start_from=109)
    def atmost(xs,b):
        if len(xs)>b:
            s.append_formula(CardEnc.atmost(xs,bound=b,vpool=pool,
                             encoding=EncType.totalizer).clauses)
    for F in cuts[a]: s.add_clause([j+1 for j in F])
    L={}
    T=[]
    for j in range(108):
        old=None
        for h in range(3):
            if h>=R:
                L[j,h]=j+1
                continue
            t,z=pool.id(),pool.id()
            T.append(t)
            L[j,h]=z
            for cl in ((-t,j+1),(-z,j+1),(-z,-t),(-(j+1),t,z)):
                s.add_clause(cl)
            if old: s.add_clause([-t,old])
            old=t
    atmost(T,R)
    tris=[]
    for l,cs in C.items():
        B=(7-l)//2
        for c in cs:
            if l==3 and R>=3:
                q=pool.id()
                tris.append(q)
                s.add_clause([q]+[-1-j for j in c])
            if R<=B:
                s.add_clause([-1-j for j in c])
            else:
                for t in combinations_with_replacement(range(l),B):
                    s.add_clause([-L[j,t.count(i)] for i,j in enumerate(c)])
    atmost(tris,2*R//3)
    # Choose the lexicographically largest retention mask among its images.
    for p in P[1:]:
        prev=None
        for j,k in enumerate(p):
            if k==j: continue
            x,y=j+1,k+1
            guard=[] if prev is None else [-prev]
            s.add_clause(guard+[x,-y])
            z=pool.id()
            s.add_clause(guard+[x,y,z])
            s.add_clause(guard+[-x,-y,z])
            prev=z
    start=monotonic()
    models=learned=0
    while monotonic()-start<secs:
        s.conf_budget(12000)
        res=s.solve_limited()
        if res is None: continue
        if not res:
            print("PROVED UNSAT",a,R,"models",models,"extra cuts",learned,flush=True)
            s.delete()
            return
        model=set(s.get_model())
        keep=[j for j in range(108) if j+1 in model]
        nb=[ALL^(1<<i) for i in range(38)]
        for j in keep:
            u,w=E[j]
            nb[u]^=1<<w
            nb[w]^=1<<u
        found=set()
        def find(I,b,x):
            if len(found)>=24 or I.bit_count()+b.bit_count()<=a: return
            if not b:
                if x: return
                while I.bit_count()>a+1:
                    i=max(bits(I),key=lambda t:(A[t]&I).bit_count())
                    I^=1<<i
                found.add(tuple(j for j,m in enumerate(end) if m&I==m))
                return
            piv=max(bits(b|x),key=lambda i:(b&nb[i]).bit_count())
            for i in bits(b&~nb[piv]):
                find(I|1<<i,b&nb[i],x&nb[i])
                b^=1<<i
                x|=1<<i
                if len(found)>=24: break
        find(0,ALL,0)
        models+=1
        if not found:
            lengths={j:1+2*sum(L[j,h] not in model for h in range(3)) for j in keep}
            print("CANDIDATE a,R,edges with lengths",a,R,
                  [(*E[j],l) for j,l in lengths.items()],flush=True)
            s.delete()
            return
        for F in sorted(found,key=lambda f:(len(f),f))[:5]:
            for f in {tuple(sorted(p[j] for j in F)) for p in P}:
                s.add_clause([j+1 for j in f])
                learned+=1
    print("unresolved",a,R,"models",models,"extra cuts",learned,
          "conflicts",s.accum_stats()['conflicts'],flush=True)
    s.delete()

for a in (13,14,15,16): run(a,46)
```
