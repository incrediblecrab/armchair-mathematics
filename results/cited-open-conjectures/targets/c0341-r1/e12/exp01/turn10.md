```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import ITotalizer
from scipy.optimize import linprog
import numpy as np

def v(r,i): return 9*r+i%9
faces=[]
for i in range(9):
    u,w,m=v(0,i),v(0,i+1),v(1,i)
    for s in range(2):
        p,q=v(2+s,i),v(2+s,i+1)
        faces.extend(tuple(sorted(f)) for f in
                     ((u,m,p),(w,q,m),(36+s,p,q),(m,q,p)))
def bits(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
ALL=(1<<38)-1
E=sorted({(u,w) for f in faces for u in f for w in f if u<w})
eid={e:j for j,e in enumerate(E)}
A=[0]*38
for u,w in E:
    A[u]|=1<<w
    A[w]|=1<<u
F=[sum(1<<u for u in f) for f in faces]
N=[F[j]|A[u]|A[w]|A[z] for j,(u,w,z) in enumerate(faces)]
edges=[tuple(eid[u,w] for u in f for w in f if u<w) for f in faces]
allowed=[sum(1<<j for j in range(i+1,72) if not N[i]&F[j]) for i in range(72)]
@cache
def hm(m):
    if not m: return 0
    u=min(bits(m),key=lambda j:(A[j]&m).bit_count())
    return 1+max(hm(m&~(A[j]|1<<j)) for j in bits((A[u]&m)|1<<u))
assert hm(ALL)==13
# For pairwise anticomplete host triangles indexed by J, let s be the
# exact maximum number of independent singletons outside their closed
# neighborhoods. Then alpha(H) >= s+2|J|-sum_{j in J} intact_j.
packs=[]
hist=Counter()
def walk(js,choices,m):
    t=len(js)
    s=hm(m)
    score=s+2*t
    hist[t,score]+=1
    if score>=14: packs.append((js,score))
    for j in bits(choices):
        walk(js+(j,),choices&allowed[j],m&~N[j])
walk((),(1<<72)-1,ALL)
print("triangle packing size / number / max score without intact triangles",
      [(t,sum(n for (k,h),n in hist.items() if k==t),
        max(h for k,h in hist if k==t)) for t in range(1+max(k for k,h in hist))],
      flush=True)
idx={f:i for i,f in enumerate(faces)}
perms=[]
for h,d,s in product(range(9),[1,-1],range(2)):
    p=[v(r^s if r>=2 else r,h+d*i-(r==1 and d==-1))
       for r in range(4) for i in range(9)]+[36+s,37-s]
    perms.append([idx[tuple(sorted(p[u] for u in f))] for f in faces])
orb=[min(p[j] for p in perms) for j in range(72)]
O=sorted(set(orb))
print("triangle orbit sizes",[orb.count(i) for i in O],flush=True)

for a in (13,14,15,16):
    R=113-7*a
    cons={}
    # Average necessary constraints over the host symmetry group. Unknowns
    # are orbit-average intact fractions, not orbit-invariant assignments.
    for js,sc in packs:
        if sc<=a: continue
        key=tuple(sum(orb[j]==i for j in js) for i in O)
        cons[key]=max(cons.get(key,0),sc-a)
    lp=linprog([orb.count(i) for i in O],
               A_ub=-np.array(list(cons),dtype=float) if cons else None,
               b_ub=-np.array(list(cons.values()),dtype=float) if cons else None,
               bounds=[(0,1)]*len(O),method='highs')
    print("a,packing orbit-count constraints,LP min intact (diagnostic)",
          a,len(cons),round(lp.fun,7),flush=True)

# Exact joint triangle-packing relaxation. Edges not needed by intact
# triangles can be omitted: this subproblem only models implications from
# the packings. Every result of UNSAT is therefore valid for the full task.
# Add the actual short-cycle inequalities on the forced retained edges:
# they catch obstructions formed collectively by several intact triangles.
C=[]
def dfs(path,b):
    u=path[-1]
    if len(path) in (3,5,7) and path[1]<u and A[u]>>path[0]&1:
        C.append(tuple(eid[min(x,y),max(x,y)] for x,y in zip(path,path[1:]+path[:1])))
    if len(path)<7:
        for i in bits(A[u]&~b&(-2<<path[0])):
            dfs(path+[i],b|1<<i)
for i in range(38): dfs([i],1<<i)
assert len(C)==2412

def test(a,seconds):
    cap=113-7*a
    pool=IDPool(start_from=109)
    s=Solver(name="cadical195")
    intact=[pool.id() for _ in faces]
    for i,es in enumerate(edges):
        for j in es: s.add_clause([-intact[i],j+1])
        s.add_clause([intact[i]]+[-1-j for j in es])
    from itertools import combinations
    cls=set()
    for js,sc in packs:
        if sc>a:
            for c in combinations(js,len(js)-(sc-a)+1):
                cls.add(c)
    base=set()
    for c in sorted(cls,key=len):
        if any(z in base for k in range(1,len(c)) for z in combinations(c,k)):
            continue
        base.add(c)
        s.add_clause([intact[i] for i in c])
    print("a, exact nonsubsumed packing clauses",a,len(base),flush=True)
    for p in perms[1:]:
        g=[]
        for i,j in enumerate(p):
            if i==j: continue
            x,y=intact[i],intact[j]
            s.add_clause(g+[x,-y])
            z=pool.id()
            s.add_clause(g+[x,y,z])
            s.add_clause(g+[-x,-y,z])
            g=[-z]
    ts=[]
    L={}
    for j in range(108):
        old=0
        for h in range(3):
            if h>=cap:
                L[j,h]=j+1
                continue
            z,x=pool.id(),pool.id()
            ts.append(x)
            for cl in [[-x,j+1],[-z,j+1],[-z,-x],[-(j+1),x,z]]:
                s.add_clause(cl)
            if old: s.add_clause([-x,old])
            old=x
            L[j,h]=z
    for c in C:
        b=(7-len(c))//2
        if cap<=b: s.add_clause([-1-j for j in c])
        else:
            for mult in combinations_with_replacement(range(len(c)),b):
                s.add_clause([-L[j,mult.count(i)] for i,j in enumerate(c)])
    rt=ITotalizer(lits=ts,ubound=cap,top_id=pool.top)
    s.append_formula(rt.cnf.clauses)
    ft=ITotalizer(lits=intact,ubound=2*cap//3,top_id=rt.top_id)
    s.append_formula(ft.cnf.clauses)
    lo,hi=0,cap+1
    start=monotonic()
    while lo<hi:
        b=cap if (lo,hi)==(0,cap+1) else (lo+hi)//2
        res=None
        while res is None and monotonic()-start<seconds:
            s.conf_budget(3000)
            res=s.solve_limited(assumptions=[-rt.rhs[b],-ft.rhs[2*b//3]])
        if res is None: break
        if not res: lo=b+1
        else:
            M=set(s.get_model())
            hi=min(hi,sum(x in M for x in ts))
    print("a,cap,necessary R lower bound,feasible relaxation upper bound",
          a,cap,lo,hi if hi<=cap else None,flush=True)
    rt.delete()
    ft.delete()
    s.delete()

for a in (13,14,15,16): test(a,52)
```
