```python
import tempfile
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="nonagon_"))
print("work directory:", work, flush=True)
src = r'''
from collections import Counter
import itertools, random, time
from pathlib import Path
import networkx as nx
from pysat.solvers import Solver

V = 38
ALL = (1 << V) - 1
def v(r,i): return 9*r+i%9
X = nx.Graph()
for i in range(9):
    u,w,m = v(0,i),v(0,i+1),v(1,i)
    for pole,r in [(36,2),(37,3)]:
        p,q=v(r,i),v(r,i+1)
        for t in [(u,m,p),(w,q,m),(pole,p,q),(m,q,p)]:
            nx.add_cycle(X,t)
E=sorted(tuple(sorted(e)) for e in X.edges())
eid={e:j for j,e in enumerate(E)}
A=[sum(1<<j for j in X[i]) for i in range(V)]
def bits(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
P=[]
for h,d,s in itertools.product(range(9),[1,-1],range(2)):
    perm=[v(r^s if r>=2 else r,h+d*i-(r==1 and d==-1))
          for r in range(4) for i in range(9)]+[36+s,37-s]
    P.append([eid[tuple(sorted((perm[u],perm[w])))] for u,w in E])
reps=sorted({min(p[j] for p in P) for j in range(len(E))})
C={l:[] for l in [3,5,7]}
def walk(path,used):
    u=path[-1]
    if len(path) in C and path[1]<u and A[u]>>path[0]&1:
        C[len(path)].append(tuple(eid[tuple(sorted((a,b)))]
                            for a,b in zip(path,path[1:]+path[:1])))
    if len(path)<7:
        for w in bits(A[u]&~used&(-2<<path[0])):
            walk(path+[w],used|(1<<w))
for i in range(V): walk([i],1<<i)
assert [len(z) for z in C.values()]==[72,252,2088]

def witnesses(keep,target,limit,rng):
    # Enumerate maximal independent sets of at least target vertices by
    # pivoted Bron--Kerbosch on the complement, then trim to target.
    nb=[ALL^(1<<i) for i in range(V)]
    for j in keep:
        u,vv=E[j]
        nb[u]^=1<<vv
        nb[vv]^=1<<u
    out=set()
    def rec(used,n,p,x):
        if len(out)>=limit or n+p.bit_count()<target: return
        if not p:
            if x: return
            t=used
            while t.bit_count()>target:
                i=max(bits(t),key=lambda j:((A[j]&t).bit_count(),rng.random()))
                t^=1<<i
            out.add(tuple(sorted(eid[i,j] for i in bits(t)
                                 for j in bits(A[i]&t&(-2<<i)))))
            return
        piv=max(bits(p|x),key=lambda i:(p&nb[i]).bit_count())
        choices=list(bits(p&~nb[piv]))
        rng.shuffle(choices)
        for i in choices:
            b=1<<i
            rec(used|b,n+1,p&nb[i],x&nb[i])
            p^=b
            x|=b
            if len(out)>=limit: break
    rec(0,0,ALL,0)
    return out

def marked_search(work,seconds=40):
    rng=random.Random(3107)
    print("mark orbit representatives:",[(j,E[j]) for j in reps],flush=True)
    master=set()
    for mark in reps:
        slv=Solver(name="cadical195")
        for l,cs in C.items():
            for c in cs:
                if l!=7 or mark not in c:
                    slv.add_clause([-1-j for j in c])
        for cut in master: slv.add_clause([1+j for j in cut])
        slv.set_phases(list(range(1,109)))
        t=time.monotonic()
        models=0
        while time.monotonic()-t<seconds:
            slv.conf_budget(3000)
            res=slv.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",mark,E[mark],flush=True)
                break
            keep={i-1 for i in slv.get_model() if 1<=i<=108}
            cuts=witnesses(keep,17,12,rng)
            models+=1
            if not cuts:
                print("HIT: mark, retained IDs:",mark,sorted(keep),flush=True)
                break
            for cut in sorted(cuts,key=lambda c:(len(c),c))[:6]:
                for p in P:
                    cl=tuple(sorted(p[j] for j in cut))
                    if cl not in master:
                        master.add(cl)
                        slv.add_clause([1+j for j in cl])
        print("mark",mark,"models",models,"distinct valid IS cuts",len(master),
              "conflicts",slv.accum_stats()["conflicts"],flush=True)
        slv.delete()
        if res is True and not cuts: break
    return master
'''
(work/"core.py").write_text(src)
exec(compile(src,"core.py","exec"))
cuts=marked_search(work)
import gzip
with gzip.open(work/"cuts16.txt.gz","wt") as f:
    for c in sorted(cuts): print(*c,file=f)
```
