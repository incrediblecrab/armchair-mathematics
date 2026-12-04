```python
import itertools as it, math
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Resolve the last slice on the six-point model, but KEEP a diagonal
# blowup only when its degree on the core is negative. Test the exact
# local inequalities needed for a lift of this smaller modification.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
core=252
L=[e for e in E if e&core==e]
J=[h for h in H if (h&core).bit_count()>=3]
bad=[h for h in H if h not in J]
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
degree={e:a-sum(v[h if h in J else h&core] for h in H if h&e==e) for e in E if e not in L}
def dual(T,r,c,rr):
    y=-rr.ineqlin.marginals; ids=np.flatnonzero(y>1e-10)
    ff=[Fraction(y[j]).limit_denominator(10000) for j in ids]
    den=math.lcm(*(f.denominator for f in ff));assert den<10**9
    yy=np.zeros(len(y),dtype=np.int64);yy[ids]=[int(t*den) for t in ff]
    assert np.all(T.T@yy<=c*den)
    return Fraction(int(r@yy),den)
def bound(c,extra=()):
    T=sparse.vstack([B,sparse.csr_matrix(np.stack([v for v,d in extra]))],format="csr") if extra else B
    r=np.r_[rhs,[d for v,d in extra]].astype(np.int64)
    rr=linprog(c,A_ub=-T,b_ub=-r,bounds=(0,None),method="highs-ds")
    if rr.success:return dual(T,r,c,rr)
    assert rr.status==2
    T=sparse.hstack([T,np.ones((T.shape[0],1),dtype=np.int64)],format="csr")
    g=np.r_[np.zeros(107,dtype=np.int64),1]
    rr=linprog(g,A_ub=-T,b_ub=-r,bounds=(0,None),method="highs-ds")
    assert rr.success and dual(T,r,g,rr)>0
    return None

print("lost-degree bounds",[(e,bound(c)) for e,c in degree.items()])
print("sum of both diagonal degrees in each face",[(p,bound(degree[1+(1<<p)]+degree[2+(1<<p)]))
                                                    for p in range(2,8)])
# Test whether any negative degree actually survives integral rounding:
# it forces lost b=1 (not 1/2), bad point excess d=1, and EVERY plane
# containing the lost line has height >=1. Incorporate all these cuts.
classes=Counter();examples=[]
for h in bad:
    g=h&core
    pair=pts(g)
    diag=[(1<<p)+(1<<s) for p in pair for s in (0,1)]
    for num in (1,2):
        for req in it.combinations(diag,num):
            extra=[(v[h]-v[g],1)]+[(w,d) for e in req for w,d in [(-degree[e],1),(v[e],1)]]
            b=bound(v[g],extra)
            classes[(g,num,str(b))]+=1
            if b is not None and b<num:
                examples.append((g,req,b))
print("bad fiber degree b_core conditioned on retained negative diagonals:",
      sorted(classes.items()),"shortfalls",examples,flush=True)

# Sharper alternative: drop ALL lost incidence constraints by checking
# the nefness of a fractional divisor A on the characteristic-zero core
# with D_core-A = sum(theta_F x_F), 0<=theta_F<1 on its SNC boundary.
# A small positive alpha component certifies bigness and triggers log KV.
# First sample the projected cone on integral nef witnesses produced
# by rational rays, not by accepting fractional LP solutions as divisors.
cf=[0]+[1<<p for p in range(2,8)]+L+[h&core for h in J]+[core]
assert len(cf)==34 and len(set(cf))==34
ncf=len(cf)-2
from scipy.optimize import milp,Bounds,LinearConstraint
def core_adj_test(bdata):
    # Start with variables (theta_1,...,theta_32, eps) and construct
    # every interval block for the nef divisor D_core-sum theta*x_F-eps*alpha.
    # eps <= 1-theta_F also enforces a positive log-terminal margin.
    fixed={m:0 for m in cf};fixed[core]=int(bdata[0])
    fixed.update({m:int(bdata[1+(E+H).index(m)]) for m in L})
    fixed.update({h&core:int(bdata[1+(E+H).index(h)]) for h in J})
    tr={m:np.zeros(ncf+1,dtype=np.int64) for m in cf}
    for j,m in enumerate(cf[1:-1]):
        if m.bit_count()==1:
            for t in L+[h&core for h in J]+[core]:
                if t&m:tr[t][j]=-1
        else:tr[m][j]=1
    tr[core][-1]=-1
    entries=[];ds=[]
    def add(dic,d):
        entries.append(dic);ds.append(d)
    for j in range(ncf):add({j:-1,ncf:-1},-1)
    nv=ncf+1
    for bot in cf:
        for top in cf:
            if bot==top or bot&top!=bot:continue
            mid=[s for s in cf if s!=bot and s!=top and s&bot==bot and s&top==s]
            # Nonnegative interval increments sufficient; all tested
            # heights monotone. Singletons ensure nonnegativity in the
            # empty-bottom case; on general intervals the minimal flats
            # partition the block and masses can be distributed there.
            loc={p:nv+i for i,p in enumerate(pts(top^bot))};nv+=len(loc)
            rr={i:int(v) for i,v in enumerate(tr[top]-tr[bot]) if v}
            rr.update({i:-1 for i in loc.values()})
            add(rr,fixed[bot]-fixed[top])
            for s in mid:
                rr={i:int(v) for i,v in enumerate(tr[bot]-tr[s]) if v}
                rr.update({loc[p]:1 for p in pts(s^bot)})
                add(rr,fixed[s]-fixed[bot])
    rr=[];cc=[];dd=[]
    for i,di in enumerate(entries):
        for j,c in di.items():rr.append(i);cc.append(j);dd.append(c)
    T=sparse.csr_matrix((dd,(rr,cc)),shape=(len(entries),nv));rhs=np.array(ds)
    c=np.zeros(nv,dtype=np.int64);c[ncf]=-1
    res=linprog(c,A_ub=-T,b_ub=-rhs,bounds=(0,None),method="highs-ds")
    if res.status==2:return "infeasible"
    assert res.success
    rat=[Fraction(float(x)).limit_denominator(100000) for x in res.x]
    den=math.lcm(*(t.denominator for t in rat));assert den<10**10
    xx=np.array([int(t*den) for t in rat],dtype=np.int64)
    assert min(xx)>=0 and np.all(T@xx>=den*rhs)
    return str(rat[ncf])
rng=np.random.default_rng(202612)
hist=Counter()
for A in (7,9,13,19):
    for rep in range(12):
        # The eight actual interval witnesses stay real. Only integral
        # height vectors are passed to the independent adjoint test.
        c=np.r_[0,rng.integers(-15,8,42),np.zeros(64)]
        lb=np.zeros(107);ub=np.full(107,A);lb[0]=ub[0]=A
        res=milp(c,integrality=np.r_[np.ones(43),np.zeros(64)],bounds=Bounds(lb,ub),
                 constraints=LinearConstraint(B,rhs,np.inf),options={"time_limit":1})
        if res.x is None:continue
        bd=np.rint(res.x[:43]).astype(int)
        assert np.max(np.abs(bd-res.x[:43]))<1e-6
        hist[(A,core_adj_test(bd))]+=1
print("core nef-plus-small-boundary test, exact positive margins by input a:",sorted(hist.items()))
```
