```python
import itertools as it, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Last integral obstruction: a=b_23+c_4567+1. Lift only the actual
# point/line blowup centers. A retained line need not be the intersection
# of two lifted arrangement hyperplanes: lifting its three collinear point
# centers suffices. Distinct strict transforms are disjoint in the special
# fiber and hence on the generic fiber by properness.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
P={h:next(n+8*c for n in range(1,8) for c in (0,1)
          if all(((p&n).bit_count()%2==c)==bool(h>>p&1) for p in range(8))) for h in H}
lines=[tuple(P[h] for h in H if h&e==e) for e in E]
assert all(a^b==c for a,b,c in lines)
def col(X):
    # Test rank <= 2 exactly by its four 3-minors.
    a,b,c=X
    return all(a[i]*(b[j]*c[k]-b[k]*c[j])-a[j]*(b[i]*c[k]-b[k]*c[i])+
               a[k]*(b[i]*c[j]-b[j]*c[i])==0 for i,j,k in it.combinations(range(4),3))
def liftmask(X):
    return sum(int(col([X[t] for t in (a,b,a^b)]))<<(n-1)
               for n,(a,b) in enumerate(allpairs,1))
allpairs=[(a,b) for a in range(1,16) for b in range(a+1,16) if b<a^b]
assert len(allpairs)==35
lid={frozenset([a,b,a^b]):i for i,(a,b) in enumerate(allpairs)}
li=[lid[frozenset(s)] for s in lines]
ori={v:tuple(v>>i&1 for i in range(4)) for v in range(1,16)}
templates={liftmask(ori)}
# Coordinate sign lifts, optimized for number of collinear triples.
# Randomness chooses only explicit integer realizations; exclusions
# never rely on completeness of this catalog.
import random
rng=random.Random(2027)
for sweep in range(240):
    X={v:tuple(t*rng.choice([-1,1]) for t in w) for v,w in ori.items()}
    for step in range(40):
        v=rng.randrange(1,16)
        supp=[i for i in range(4) if v>>i&1]
        cand=[]
        for signs in it.product([-1,1],repeat=max(0,len(supp)-1)):
            arr=[0]*4
            for i,s in zip(supp,(1,*signs)):arr[i]=s
            X[v]=tuple(arr);mask=liftmask(X);cand.append((mask.bit_count(),rng.random(),mask,X[v]))
        _,_,mask,X[v]=max(cand)
    if mask.bit_count()>=24:templates.add(mask)
# Generate the induced GL(4,2) permutations once, including choices
# that take the unused fifteenth point to a different position.
perms=[]
for a,b,c,d in it.permutations(range(1,16),4):
    if c==a^b or d in (a^b,a^c,b^c,a^b^c):continue
    im=[(a if t&1 else 0)^(b if t&2 else 0)^(c if t&4 else 0)^(d if t&8 else 0)
        for t in range(16)]
    perms.append([lid[frozenset(im[t] for t in s)] for s in lines])
perms=np.array(perms,dtype=np.uint8)
assert perms.shape==(20160,28)
bits=2**np.arange(28,dtype=np.int64)
allbad=set()
for mask in templates:
    bad=np.array([1-(mask>>j&1) for j in range(35)],dtype=np.uint8)
    allbad.update(map(int,np.unique(bad[perms]@bits)))
# Keep the shortest failure clauses first. Removing redundant lifts
# does not weaken the soundness of any exclusion.
badsets=sorted(allbad,key=lambda t:(t.bit_count(),t))
small=[]
for t in badsets:
    if t.bit_count()>8:break
    if not any((s&t)==s for s in small):small.append(t)
print("lift templates by full collinear-triple count",dict(Counter(v.bit_count() for v in templates)),
      "distinct lifts",len(allbad),"minimal failure clauses (<=8)",
      dict(Counter(v.bit_count() for v in small)),flush=True)
def labels(mask):return [E[i] for i in range(28) if mask>>i&1]
old=[3,5,6,9,10,12,48,80,96]
oldmask=sum(1<<E.index(e) for e in old)
print("prior unresolved set fits an explicit lift:",any(not(t&oldmask) for t in badsets),flush=True)

U=np.eye(107,dtype=np.int64);a=U[0];v=dict(zip(E+H,U[1:43]));mu=U[43:51]
z={(p,t):U[51+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
rows=[];ds=[]
def cut(x,d=0):rows.append(x);ds.append(d)
cut(a,6);cut(a-sum(mu))
for m in E+H:cut(sum(mu[p] for p in pts(m))-v[m])
neg={e:sum(v[h] for h in H if h&e==e)-a for e in E}
for h in H:
    cut(a-v[h],3)
    for p in pts(h):cut(v[h]-sum(v[e] for e in E if e&h==e and e>>p&1))
    for e in E:
        if e&h==e and e<(h^e):cut(v[h]-v[e]-v[h^e])
for e in E:cut(2*v[e]-neg[e]);cut(a-v[e],5)
for e,f in it.combinations(E,2):
    if not e&f:cut(a-v[e]-v[f],3)
for p in range(8):
    cut(a-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-v[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-v[h])
off=a-v[12]-v[240]
cut(off,1);cut(-off,-1);cut(v[12],2);cut(v[240],4)
B=sparse.csr_matrix(np.stack(rows));rhs=np.array(ds)
goal=np.r_[np.zeros(107,dtype=np.int64),1]
def cert(T,r,c,rr):
    y=-rr.ineqlin.marginals; ids=np.flatnonzero(y>1e-10)
    ff=[Fraction(y[j]).limit_denominator(10000) for j in ids]
    den=math.lcm(*(f.denominator for f in ff)); assert den<10**9
    yy=np.zeros(len(y),dtype=np.int64);yy[ids]=[int(t*den) for t in ff]
    assert np.all(T.T@yy<=c*den)
    return Fraction(int(r@yy),den)
# Edge e can only be necessary if b_e>=2, or if its center has
# negative pushdown degree, i.e. neg_e>=1. Certify the unavailable
# alternatives before the SAT/LP hitting-set search.
possible=[]
for e in E:
    ty=[]
    for typ,expr,d in [(0,v[e],2),(1,neg[e],1)]:
        rr=linprog(-expr,A_ub=-B,b_ub=-rhs,bounds=(0,None),method="highs-ds")
        if rr.status==3 or rr.success and -rr.fun>=d-1e-8:ty.append(typ)
        else:assert rr.success and cert(B,rhs,-expr,rr)>-d
    possible.append(ty)
from pysat.solvers import Solver
# 1..28: need to retain; 29..56: chosen because b>=2; otherwise neg>=1.
sat=Solver(name="g3")
for t in badsets:
    sat.add_clause([i+1 for i in range(28) if t>>i&1])
for i,ty in enumerate(possible):
    if not ty:sat.add_clause([-i-1])
    if 0 not in ty:sat.add_clause([-i-29])
    if 1 not in ty:sat.add_clause([-i-1,i+29])
# Denote an exclusion by (edge,motive); blocking only the nonzero
# multipliers of the exact Farkas certificate yields a valid short clause.
stats=Counter();examples=[]
deadline=time.monotonic()+120
while time.monotonic()<deadline and sat.solve():
    model=set(sat.get_model())
    req=[(i,int(i+29 not in model)) for i in range(28) if i+1 in model]
    ext=[v[E[i]] if typ==0 else neg[E[i]] for i,typ in req]
    C=sparse.vstack([B,sparse.csr_matrix(np.stack(ext))],format="csr")
    b=np.r_[rhs,[2-typ for _,typ in req]]
    T=sparse.hstack([C,np.ones((C.shape[0],1),dtype=np.int64)],format="csr")
    rr=linprog(goal,A_ub=-T,b_ub=-b,bounds=(0,None),method="highs-ds")
    assert rr.success
    stats["LPs"]+=1
    if rr.fun>1e-8:
        assert cert(T,b,goal,rr)>0
        used=[t for t,y in zip(req,-rr.ineqlin.marginals[B.shape[0]:]) if y>1e-10]
        # Tseitin variables for the conjunction of retention and its chosen motive.
        cc=[]
        for i,typ in used:
            var=57+2*i+typ
            sat.add_clause([-(i+1),-(i+29) if typ==0 else i+29,var])
            cc.append(-var)
        sat.add_clause(cc)
        stats["exact dual exclusions"]+=1
    else:
        sol=rr.x
        examples.append(([(E[i],typ) for i,typ in req],float(sol[0]),
                         [(m,round(float(sol[1+j]),3)) for j,m in enumerate(E+H) if sol[1+j]>1e-8]))
        break
print("orbit5 k=1 retained-incidence search",dict(stats),
      "status","LP survivor" if examples else "cutoff" if time.monotonic()>=deadline else "exhausted",
      "first nonexcluded branch",examples,flush=True)
```
