```python
import itertools as it, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from pysat.solvers import Solver

# Orbit 5, k=1: allow blowing up only a subset of the three exceptional
# fibers on the six-point deletion. The other centers to retain are
# determined by their degrees, not by whether their original height was 1.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
core=252
gs=[12,48,192]
bad=[g+3 for g in gs]
U=np.eye(107,dtype=np.int64);a=U[0];v=dict(zip(E+H,U[1:43]));mu=U[43:51]
z={(p,t):U[51+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
rows=[];ds=[]
def cut(x,d=0):rows.append(x);ds.append(d)
cut(a,6);cut(a-sum(mu))
for m in E+H:cut(sum(mu[p] for p in pts(m))-v[m])
for h in H:
    cut(a-v[h],3)
    for p in pts(h):cut(v[h]-sum(v[e] for e in E if e&h==e and e>>p&1))
    for e in E:
        if e&h==e and e<(h^e):cut(v[h]-v[e]-v[h^e])
for e in E:
    cut(a+2*v[e]-sum(v[h] for h in H if h&e==e));cut(a-v[e],5)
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
deg={e:a-sum(v[h if h not in bad else h&core] for h in H if h&e==e) for e in E if e&3}
delta={g:v[g+3]-v[g] for g in gs}

# In coordinates [d,A,B,C] the six planes are A=0,A=-d etc.
# Each paired core line is a side of the triangle d=0. A lost
# diagonal for (p,s) meets that side at ratio (-1)^(p_low xor s).
# Opposite slack labels on opposite faces therefore lift to the SAME
# fiber; equal slack labels on opposite faces need not share a fiber.
def det3(X):
    a,b,c=X
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def positions(ori):
    t=[(-1)**s for s in ori]
    return [(0,1,t[0]),(1,0,t[1]),(1,t[2],0)]
orient=list(it.product(range(2),repeat=3))
print("collinear sign triples if the line 01 is retained:",
      [o for o in orient if det3(positions(o))==0],flush=True)

sat=Solver(name="g3"); nv=0; expr={}; names={}; cache={}
def var():
    global nv
    nv+=1;return nv
true=var();sat.add_clause([true])
def both(ls):
    ls=set(ls);ls.discard(true)
    if -true in ls or any(-i in ls for i in ls):return -true
    if not ls:return true
    if len(ls)==1:return next(iter(ls))
    key=tuple(sorted(ls))
    if key not in cache:
        u=var();cache[key]=u
        for t in ls:sat.add_clause([-u,t])
        sat.add_clause([u]+[-t for t in ls])
    return cache[key]
def either(ls):return -both([-t for t in ls])
def test(name,c,d):
    t=var();expr[t]=(c,int(d));names[t]=name;return t
def ge(name,c,ds):
    w=[test((name,d),c,d) for d in ds]
    for i,j in zip(w,w[1:]):sat.add_clause([-j,i])
    return w
reserve={g:[true]+ge(("b",g),v[g],[1,2,3,4,5]) for g in gs}
ex={g:test(("fiber excess",g),delta[g],1) for g in gs}
b01=test("b01",v[3],1)
deg01=[true]+ge("deg01",deg[3],[1,2,3])
D={}
for g in gs:
    for p in pts(g):
        for s in (0,1):
            e=(1<<p)+(1<<s)
            D[p,s]=ge(("deg",e),deg[e],[0,1])
# These local cuts follow from turn 17 or directly from integrality,
# delta_e>=0 and the plane-star inequalities.
sat.add_clause([deg01[1]])
for g in gs:
    for p in pts(g):
        sat.add_clause([D[p,0][0],D[p,1][1]])
        sat.add_clause([D[p,1][0],D[p,0][1]])
        for s in (0,1):sat.add_clause([D[p,s][0],ex[g]])
    sat.add_clause([-b01,ex[g]])
sat.add_clause([reserve[12][2]])
def omit(g,l01):
    # The unmodified fiber intersects each retained diagonal once
    # and also intersects 01 if retained. Its degree after blowing
    # them up must be nonnegative. A discarded diagonal meeting
    # its retained partner has degree >=1 by the two-degree sum cut.
    ng=[-D[p,s][0] for p in pts(g) for s in (0,1)]
    return both([either([reserve[g][j+l01]]+[-b for b in ss])
                 for j in range(5) for ss in it.combinations(ng,j)])
def take(g,sign):
    # A chosen fiber costs 1. A diagonal of core degree <=0 now
    # needs retention. All such diagonals must meet the chosen fiber
    # in the lift. The omitted ones then have degree >=0.
    return both([ex[g]]+[D[p,s][1] for p in pts(g) for s in (0,1)
                         if ((p&1)^s)!=sign])
for l01 in (0,1):
    for o in orient:
        if l01 and det3(positions(o)):continue
        for S in range(8):
            success=[(b01 if l01 else deg01[S.bit_count()])]
            success += [take(g,o[j]) if S>>j&1 else omit(g,l01) for j,g in enumerate(gs)]
            sat.add_clause([-t for t in success])
print("no-compatible-modification circuit:",len(expr),"integer predicates;",nv,"Boolean variables",flush=True)

def dual(T,r,rr):
    y=-rr.ineqlin.marginals; ids=np.flatnonzero(y>1e-10)
    ff=[Fraction(y[j]).limit_denominator(100000) for j in ids]
    den=math.lcm(*(f.denominator for f in ff));yy=[int(f*den) for f in ff]
    # Normalize the common-violation column with an exact inequality;
    # rounding error here should never invalidate an otherwise good ray.
    den=max(den,sum(yy))
    assert max([den]+yy)<10**10
    w=np.zeros(len(y),dtype=np.int64);w[ids]=yy
    assert np.all((T.T@w)[:-1]<=0) and (T.T@w)[-1]<=den
    assert int(r@w)>0
    return set(map(int,ids))
stats=Counter();deadline=time.monotonic()+210;example=None
while time.monotonic()<deadline and sat.solve():
    model=set(sat.get_model())
    picks=[i if i in model else -i for i in expr]
    extra=[];er=[]
    for lit in picks:
        c,d=expr[abs(lit)]
        extra.append(c if lit>0 else -c);er.append(d if lit>0 else 1-d)
    C=sparse.vstack([B,sparse.csr_matrix(np.stack(extra))],format="csr");r=np.r_[rhs,er]
    T=sparse.hstack([C,np.ones((C.shape[0],1),dtype=np.int64)],format="csr")
    goal=np.r_[np.zeros(107,dtype=np.int64),1]
    rr=linprog(goal,A_ub=-T,b_ub=-r,bounds=(0,None),method="highs-ds")
    assert rr.success
    stats["LPs"]+=1
    if rr.fun>1e-8:
        ids=dual(T,r,rr)
        corel=[lit for j,lit in enumerate(picks,B.shape[0]) if j in ids]
        sat.add_clause([-t for t in corel]);stats["exact dual clauses"]+=1
    else:
        sol=rr.x[:107]
        example=(round(float(sol[0]),4),
                 [(g,round(float(v[g]@sol),3),round(float(delta[g]@sol),3),
                   [round(float(deg[(1<<p)+(1<<s)]@sol),3) for p in pts(g) for s in (0,1)]) for g in gs],
                 (round(float(v[3]@sol),3),round(float(deg[3]@sol),3)),
                 [(m,round(float(v[m]@sol),3)) for m in E+H if v[m]@sol>1e-7])
        break
print("orbit5 k=1 compatible fiber-choice test",dict(stats),
      "status","LP survivor" if example else "cutoff" if time.monotonic()>=deadline else "exhausted",
      "nonexcluded data (not a counterexample)",example,flush=True)
```
