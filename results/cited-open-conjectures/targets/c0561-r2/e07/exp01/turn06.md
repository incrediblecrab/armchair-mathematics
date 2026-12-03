```python
from math import comb
from itertools import permutations
from time import monotonic
from multiprocessing import Process
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import IDPool

def solve(k,p,inc,cap):
    start=monotonic()
    d=6
    N=1<<k
    m=2*d+3-k
    pool=IDPool()
    x={(i,b):pool.id(('x',i,b)) for i in range(N) for b in (0,1)
       if k-p-1<=i.bit_count()-b<=p}
    occ={i:pool.id(('occ',i)) for i in range(N) if any((i,b) in x for b in (0,1))}
    C=[]
    for i,z in occ.items():
        vs=[x[i,b] for b in (0,1) if (i,b) in x]
        C.append([-z]+vs)
        C.extend([[-v,z] for v in vs])
    for (i,b),u in x.items():
        if b: continue
        for j in [i]+[i|(1<<a) for a in range(k) if not i>>a&1]:
            if (j,1) in x:C.append([-u,-x[j,1]])
    for P in range(N):
        q=d+1-P.bit_count()
        raw=set()
        R=P
        while True:
            for t in range(q+1):
                raw.add(frozenset(v for (i,b),v in x.items() if i&P==R and
                                  t<=d+1+b-i.bit_count()<=m-q+t))
            if not R:break
            R=(R-1)&P
        sm=[]
        for g in sorted(raw,key=lambda g:(len(g),sorted(g))):
            if not any(z<=g for z in sm):sm.append(g)
        if not sm[0]:continue
        ww=[]
        for g in sm:
            if len(g)==1:
                ww.append(-next(iter(g)))
                continue
            w=pool.id()
            ww.append(w)
            C.extend([[-w,-v] for v in g])
        C.append(ww)

    # Break coordinate-permutation and global-complement symmetry using one
    # fixed lexicographic order, first on occupancy and then on orbit bits.
    order=[('z',i,-1) for i in sorted(occ,key=lambda i:(abs(2*i.bit_count()-k),i))]
    order += [('x',i,b) for i,b in sorted(x)]
    def var(e):
        kind,i,b=e
        return occ[i] if kind=='z' else x[i,b]
    ident=tuple(range(k))
    for perm in permutations(range(k)):
        moved=sum(a!=b for a,b in enumerate(perm))
        for flip in (0,1):
            if not moved and not flip:continue
            depth=len(order) if moved<=2 else 12
            img=[sum(1<<perm[j] for j in range(k) if i>>j&1)^(N-1 if flip else 0)
                 for i in range(N)]
            eq=None
            for pos,(kind,i,b) in enumerate(order[:depth]):
                a=var((kind,i,b))
                v=var((kind,img[i],b^flip if kind=='x' else -1))
                if a==v:continue
                prefix=[] if eq is None else [-eq]
                C.append(prefix+[a,-v])
                eq=pool.id()
                C.append(prefix+[a,v,eq])
                C.append(prefix+[-a,-v,eq])
    tr=ITotalizer(lits=[-v for v in occ.values()],ubound=len(occ)-inc,top_id=pool.top)
    with Solver(name='cadical195',bootstrap_with=C+tr.cnf.clauses) as s:
        lo,hi=inc,cap
        print("start",k,p,"range",lo,hi,"vars/clauses",s.nof_vars(),s.nof_clauses(),flush=True)
        while lo<hi:
            mid=(lo+hi+1)//2
            sat=s.solve(assumptions=[-tr.rhs[len(occ)-mid]])
            if sat:
                model={v for v in s.get_model() if v>0}
                L,H=(sum(1<<i for (i,b),v in x.items() if b==j and v in model) for j in (0,1))
                lo=(L|H).bit_count()
                assert lo>=mid and L&H==0
                print("witness",k,p,lo,L,H,flush=True)
            else:hi=mid-1
            print("bounds",k,p,lo,hi,"sec",round(monotonic()-start,2),flush=True)
    tr.delete()

for k,p,inc,hi,budget in [(5,2,4,6,6),(5,3,12,16,6),(5,4,17,26,6),(5,5,18,28,8),
                          (6,3,16,22,55),(6,4,31,42,60),(6,5,37,54,60),(6,6,38,56,60)]:
    job=Process(target=solve,args=(k,p,inc,hi))
    job.start()
    job.join(budget)
    if job.is_alive():
        job.terminate()
        job.join()
        print("timed out",k,p,flush=True)
    elif job.exitcode:
        print("backend failed",job.exitcode,flush=True)
        break
```
