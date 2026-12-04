```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
import time
import numpy as np
from pysat.card import ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Extend the sharp 4x3 test to an arbitrary 4x4 subrectangle. A positive
# result applies to ALL 85-term tables, including those using 5 or 6 columns,
# whenever four columns already exceed the avoiding threshold.
start=time.monotonic()
pool=IDPool()
sat=Cadical195()
b=[[tuple(pool.id() for _ in range(8)) for j in range(4)] for i in range(4)]
for row in b:
    for v in row:
        for u,w in zip(v,v[1:]): sat.add_clause([-w,u])

@lru_cache(None)
def rect(I,J):
    return tuple(z for i in range(4) if I>>i&1 for j in range(4) if J>>j&1 for z in b[i][j])
@lru_cache(None)
def un(ls):
    if len(ls)<=1: return ls
    with ITotalizer(lits=ls,ubound=len(ls)-1,top_id=pool.top) as obj:
        pool.top=obj.top_id
        sat.append_formula(obj.cnf.clauses)
        return tuple(obj.rhs)
def descending(a,b):
    v,w=un(tuple(-z for z in a)),un(b)
    for k in range(1,len(b)+1): sat.add_clause([-w[k-1],-v[len(a)-k]])
for i in range(3):
    descending(rect(1<<i,15),rect(2<<i,15))
    descending(rect(15,1<<i),rect(15,2<<i))
# By turn 7, a miss must have <=72 in every three rows or three columns.
for ls in (rect(7,15),rect(15,7)): sat.add_clause([-un(ls)[72]])
deficits=un(tuple(-z for z in rect(15,15)))
sat.add_clause([-deficits[128-81]])

M=np.array([[(m>>i)&1 for i in range(4)] for m in range(1,16)],dtype=np.int16)
sizes=M.sum(1)
profiles={}
for p in combinations_with_replacement(range(33),4):
    if sum(p)>=81 and sum(p[1:])<=72:
        profiles.setdefault(sum(p),[]).append(p[::-1])
lo_rect=[]; hi_rect=[]
for mass,ps in profiles.items():
    p=np.array(ps)
    s=p@M.T
    mn,mx=s.min(0),s.max(0)
    rowlo=np.stack([(np.maximum(0,p-8*(4-k))@M.T).min(0) for k in range(5)],1)[:,sizes]
    rowhi=np.stack([(np.minimum(p,8*k)@M.T).max(0) for k in range(5)],1)[:,sizes]
    lo_rect.append(np.maximum(np.maximum(rowlo,rowlo.T),mn[:,None]+mn-mass))
    hi_rect.append(np.minimum(rowhi,rowhi.T))
lb=np.min(lo_rect,axis=0)
ub=np.max(hi_rect,axis=0)
margin=np.array([p for p in product((0,9,18,27),repeat=4) if sum(p)==45],dtype=np.int16)
need=margin@M.T
cuts=need[:,None,:,None]+need[None,:,None,:]-45
possible=(cuts<=ub).all(axis=(2,3))
nc=(cuts>lb).sum(axis=(2,3))
lookup={tuple(r):i for i,r in enumerate(margin)}
learned=set()
def block(a,c):
    if (a,c) in learned or not possible[a,c]: return
    learned.add((a,c))
    ii,jj=np.where(cuts[a,c]>lb)
    sat.add_clause([-un(rect(int(i)+1,int(j)+1))[int(cuts[a,c,i,j])-1]
                    for i,j in zip(ii,jj)])
def orbit(a,c):
    ar=[lookup[r] for r in set(permutations(margin[a]))]
    cr=[lookup[r] for r in set(permutations(margin[c]))]
    for i in ar:
        for j in cr:
            block(i,j); block(j,i)

def trace(x,r,c):
    @lru_cache(None)
    def dp(j,rem):
        if j==4: return () if not any(rem) else None
        for u in product(*(range(1+min(rem[i],int(x[i,j]))) for i in range(3))):
            v=u+(c[j]-sum(u),)
            if not 0<=v[3]<=min(rem[3],x[3,j]): continue
            z=dp(j+1,tuple(h-k for h,k in zip(rem,v)))
            if z is not None: return (v,)+z
        return None
    y=dp(0,tuple(map(int,r)))
    assert y is not None
    return y

# This mass-80 miss needs no computation: its last two columns have
# capacity 8, and each row then has only 16 available in the first two.
best=np.array([[8,8,2,2]]*4)
low,high=80,max(profiles)
num=0
while low<high and time.monotonic()-start<245:
    L=85 if num==0 and low<85<=high else (low+high+1)//2
    sat.conf_budget(18000)
    ans=sat.solve_limited(assumptions=[-deficits[128-L]])
    if ans is None: continue
    if not ans:
        high=L-1
        print("UNSAT at mass >=",L,"interval",low,high,"learned",len(learned),flush=True)
        continue
    model=set(sat.get_model())
    x=np.array([[sum(z in model for z in v) for v in row] for row in b])
    mass=int(x.sum())
    assert mass>=L and np.all(np.diff(x.sum(1))<=0) and np.all(np.diff(x.sum(0))<=0)
    cap=M@x@M.T
    ok=(cuts<=cap).all(axis=(2,3))
    num+=1
    if not ok.any():
        low,best=mass,x
        print("new divisible-margin miss",mass,x.tolist(),flush=True)
    else:
        a,c=np.unravel_index(np.argmin(np.where(ok,nc,10000)),ok.shape)
        assert (a,c) not in learned
        y=trace(x,margin[a],margin[c])
        orbit(a,c)
        if num==1: print("first proposed table",x.tolist(),"selected columns",y,flush=True)
sat.delete()
assert not (cuts<=(M@best@M.T)).all(axis=(2,3)).any()
print("4x4 maximum avoiding all divisible margins: certified interval",low,high,
      "largest miss",best.tolist(),"master proposals",num,"learned pairs",len(learned))
print("Every length-85 additive table with four columns of total at least",high+1,
      "has N45>0. A divisible-margin miss alone is NOT a rank-five counterexample.")
```
