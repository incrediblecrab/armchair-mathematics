```python
from pathlib import Path
import sys
work = Path("/tmp/ktt7_csgmwx4x")
sys.path.insert(0,str(work))
src = r'''
from h7 import *
from pysat.solvers import Solver
from scipy.optimize import linprog
from functools import lru_cache
import sympy as sp

powers = np.uint64(1) << np.arange(63,dtype=np.uint64)
def rowmasks(a): return (a.astype(np.uint64) @ powers)
neg1=rowmasks(moves<0)
neg2=rowmasks(moves<-1)
def mask(a): return int(powers[a].sum(dtype=np.uint64))
def indices(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def fourth_clauses(m):
    u=DB[m-1]; z=mask(u==0); clauses=set()
    for sign in (0,1,-1):
        s=np.abs(u)+sign*u
        # A zero DU row has either slack zero or slack at least one.
        # All other midpoint slacks are relaxed down to |DU|.
        bad1=mask((u!=0)&(s==0))
        bad2=mask((u==0)|((u!=0)&(s<2)))
        possible=((neg1 & np.uint64(bad1))==0)&((neg2 & np.uint64(bad2))==0)
        if sign<=0: possible[m-1]=False
        if sign>=0: possible[N+m-1]=False
        clauses.update(map(int,np.unique(neg1[possible]&np.uint64(z))))
    minimal=[]
    for c in sorted(clauses,key=lambda t:(t.bit_count(),t)):
        if not any((c&v)==v for v in minimal): minimal.append(c)
    return z,minimal

@lru_cache(maxsize=16384)
def dependencies(z):
    # Return either an exact inward vector or a positive dependence
    # supported on rows of rank >=13. LP is only a witness finder.
    ix=list(indices(z))
    if not ix: return ('inward',(0,)*15)
    a=D[ix].astype(int)
    k=len(ix)
    lp=linprog(np.r_[np.zeros(15),-np.ones(k)],
               A_ub=np.c_[-a,np.eye(k)],b_ub=np.zeros(k),
               bounds=[(None,None)]*15+[(0,1)]*k,method="highs")
    assert lp.success,lp.message
    from fractions import Fraction
    import math
    def integral(x):
        f=[Fraction(float(v)).limit_denominator(100000) for v in x]
        d=math.lcm(*(t.denominator for t in f))
        return [int(t*d) for t in f]
    v=integral(lp.x[:15]); av=a@np.array(v,dtype=object)
    assert min(av)>=0
    tight=[j for j in range(k) if av[j]==0]
    # Modular rank >=13 would suffice, but use exact integer row reduction.
    if len(tight)<13 or sp.polys.matrices.DomainMatrix.from_list_sympy(
            len(tight),15,a[tight].tolist()).rank()<=12:
        return ('inward',tuple(v))
    y=np.array(integral(-lp.ineqlin.marginals),dtype=object)
    assert min(y)>=0 and not any(y@a)
    supp=np.flatnonzero(y>0)
    assert len(supp)>=13 and sp.polys.matrices.DomainMatrix.from_list_sympy(
        len(supp),15,a[supp].tolist()).rank()>=13
    return ('forced',sum(1<<ix[j] for j in supp))

def trial(m,limit=250):
    z,clauses=fourth_clauses(m)
    # SAT variable r+1 means row r is tight at A. A fourth-hive
    # clause requires at least one blocking row to stay tight.
    with Solver(name='g4',bootstrap_with=[[r+1 for r in indices(c)] for c in clauses]) as sol:
        sol.add_clause([63,-63])
        sol.set_phases([-(r+1) for r in indices(z)])
        cuts=[]
        for _ in range(limit):
            if not sol.solve():
                return "UNSAT",len(clauses),cuts,None
            zz=sum(1<<(l-1) for l in sol.get_model() if l>0)&z
            kind,cert=dependencies(zz)
            if kind=="inward":
                return "abstract survivor",len(clauses),cuts,(zz,cert)
            cuts.append(cert)
            sol.add_clause([-(r+1) for r in indices(cert)])
        return "limit",len(clauses),cuts,None
'''
(work/"face7.py").write_text(src)
from face7 import *
from time import monotonic
surv=list(map(int,(work/"survivors.txt").read_text().split()))
t=monotonic()
for m in surv[:25]:
    status,nc,cuts,example=trial(m)
    print(m,status,"fourth/face clauses",nc,len(cuts),
          "tight-mask,inward" if example else "", example or "")
print("elapsed",round(monotonic()-t,2))
```
