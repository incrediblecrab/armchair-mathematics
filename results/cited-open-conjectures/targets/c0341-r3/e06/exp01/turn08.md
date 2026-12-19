```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csr_matrix

# Search the whole icosahedral profile space, not just dense unit skeletons.
# For fixed p, T(p) is a minimum of affine dual objectives. Optimize those
# objectives back over eligible integer p, keeping exact certificates at records.
start = time.monotonic()
rng = np.random.default_rng(413928)
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
rows, rhs = [], []
def walk(s,path):
    for w in G[path[-1]]:
        if w==s and len(path)>=3 and path[1]<path[-1]:
            cyc=[ix[tuple(sorted(e))] for e in zip(path,path[1:]+(s,))]
            for h in range(1,len(cyc)+1,2):
                if 2*len(cyc)-h>7:
                    continue
                for neg in it.combinations(cyc,h):
                    a=np.zeros(30,dtype=np.int8)
                    a[cyc]=1
                    a[list(neg)]=-1
                    rows.append(a)
                    rhs.append(9*((1-h)//2))
        elif w>s and w not in path and len(path)<7:
            walk(s,path+(w,))
for v in G:
    walk(v,(v,))
C = csr_matrix(np.array(rows))
rhs = np.array(rhs)
con = LinearConstraint(C,rhs,np.inf)
assert len(rows)==3272

bits = ((np.arange(4096)[None,:] >> np.arange(12)[:,None])&1).astype(np.int32)
S = 1-2*bits
D = np.array([bits[u]^bits[v] for u,v in E])
H = np.vstack((D,1-D))
# Use the dual with generated mask constraints, retaining a warm mask pool.
A = np.vstack((S,H)).T
pool = set([0,4095]+list(map(int,rng.choice(4096,180,replace=False))))
freq = Counter()
def price(p):
    global pool
    L = np.r_[2*p,9-2*p]
    c = np.r_[np.ones(12),L]
    active = set(pool)
    for rep in range(150):
        ids=np.array(sorted(active))
        r=linprog(c,A_ub=-A[ids],b_ub=-np.ones(len(ids)),
                  bounds=[(None,None)]*12+[(0,None)]*60,method="highs-ds")
        if r.status==3:
            active.update(range(4096))
            continue
        assert r.success,r.message
        vals=np.einsum("ij,j->i",A,r.x)
        if vals.min()>=1-1e-8:
            weights=-r.ineqlin.marginals
            nz=weights>1e-9
            supp=ids[nz]
            freq.update(map(int,supp))
            pool=set(t for t,_ in freq.most_common(85))|set(map(int,supp))|{0,4095}
            return r.fun,r.x,supp,weights[nz]
        ix0=np.argpartition(vals, min(32,len(vals)-1))[:32]
        active.update(map(int,ix0[vals[ix0]<1-1e-8]))
    raise RuntimeError("mask pricing stalled")

def exact(p,z,supp,mass):
    def integers(v):
        q=[Fraction(float(x)).limit_denominator(10**7) for x in v]
        den=math.lcm(*(t.denominator for t in q))
        return den,np.array([int(t*den) for t in q],dtype=object)
    den,u=integers(z)
    assert min(u[12:])>=0
    assert min(A@u)>=den
    L=np.r_[2*p,9-2*p]
    upper=Fraction(sum(u[:12])+L@u[12:],den)
    dx,x=integers(mass)
    primal=(min(x)>=0 and all(S[:,supp]@x==dx)
            and all(H[:,supp]@x<=L.astype(object)*dx))
    lower=Fraction(sum(x),dx) if primal else None
    return upper,lower,den,[(i,int(t)) for i,t in enumerate(u) if t]

def profile(c,lo,hi):
    r=milp(c,integrality=np.ones(30),bounds=Bounds(lo,hi),constraints=con,
           options={"time_limit":0.65,"mip_rel_gap":0.0})
    if r.x is None:
        return None
    p=np.rint(r.x).astype(np.int32)
    assert np.all(C@p>=rhs) and np.all(lo<=p) and np.all(p<=hi)
    return p

L0=np.array((2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1))
L=L0.copy()
L[[2,5,6,12,14,15,17,24,29]]+=2
lo0=np.ones(30,dtype=int)
hi0=4*lo0
reflo=np.where(L%2,(9-L)//2,lo0)
refhi=np.where(L%2,hi0,L//2)
seen={}
records=[]
trends=Counter()
seed_sources=Counter()
best=10
closest=None
attempt=0
while time.monotonic()-start<225:
    attempt+=1
    lo,hi=lo0.copy(),hi0.copy()
    c=rng.normal(size=30)
    mode=attempt%10
    if mode in (1,2):
        lo,hi=reflo.copy(),refhi.copy()
        if mode==2:
            free=rng.choice(30,rng.integers(6,23),replace=False)
            lo[free],hi[free]=1,4
        source="reference/relaxation"
    elif mode in (3,4,5,6,7) and records:
        source="dual descent"
        t,old,grad=records[rng.integers(len(records))] if mode in (3,4) else records[0]
        if mode in (4,6):
            fixed=rng.choice(30,rng.integers(3,14),replace=False)
            lo[fixed]=hi[fixed]=old[fixed]
        amp=rng.choice((0.002,0.06,0.2,0.55))
        c=grad+amp*c*max(0.1,max(abs(grad)))
    else:
        source="global integer optimization"
        if mode==8:
            hi[rng.choice(30,18,replace=False)]=3
    p=profile(c,lo,hi)
    if p is None or tuple(p) in seen:
        continue
    t,z,supp,mass=price(p)
    seen[tuple(p)]=t
    seed_sources[source]+=1
    trends[round(t,5)]+=1
    grad=2*(z[12:42]-z[42:])
    key=tuple(np.round(grad,7))
    if max(abs(grad))>1e-8 and all(tuple(np.round(v,7))!=key for _,_,v in records):
        records.append((t,p.copy(),grad))
        records.sort(key=lambda rec:rec[0])
        if len(records)>65:
            records.pop()
    if t<best-1e-7:
        upper,lower,den,dual=exact(p,z,supp,mass)
        best=t
        closest=(p.copy(),upper,lower,den,dual)
        print("record: T upper/lower",str(upper),str(lower),"chi if equal",
              str(2*upper/(upper-1)) if upper==lower else None,
              "p lex","".join(map(str,p)),"unit edges",int(sum(p==4)),"source",source,
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if upper<7:
            break
print("distinct eligible profiles",len(seen),"sources",dict(seed_sources),
      "numeric T histogram",sorted(trends.items())[:25],flush=True)
if closest is not None:
    p,ub,lb,den,du=closest
    print("best exact T upper",str(ub),"lower",str(lb),"p",p.tolist(),
          "dual denominator",den,"nonzeros in [S(12),delta(30),1-delta(30)]",du)
```
