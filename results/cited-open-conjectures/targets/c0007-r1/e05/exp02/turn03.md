```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import itertools as it, math, time, collections
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Generate permutation-averaged four-root cuts first. They apply to every
# ordered mask: averaging is over root labellings, NOT over the host order
# in the AP6 test. There are far fewer distinct columns at this stage.
p = list(it.combinations(range(6),2))
P = {ij:h for h,ij in enumerate(p)}
def bit(i,j): return P[tuple(sorted((i,j)))]
def mask(es): return sum(1<<bit(i,j) for i,j in es)
ap = mask(zip((0,5,1,4,2),(5,1,4,2,3)))
five = [mask(it.combinations(s,2)) for s in it.combinations(range(6),5)]
allowed = [m for m in range(32768) if (m&ap)!=ap and all(m&t for t in five)]
perm = [[bit(s[i],s[j]) for i,j in p] for s in it.permutations(range(6))]
cl = {}; reps = []
for m in allowed:
    if m in cl: continue
    jj = len(reps); reps.append(m)
    es = [h for h in range(15) if (m>>h)&1]
    for pi in perm: cl[sum(1<<pi[h] for h in es)] = jj
n = len(reps)
e = np.array([m.bit_count() for m in reps],dtype=np.int64)
print("ordered masks",len(allowed),"unordered column classes",n,flush=True)
q = list(it.combinations(range(4),2))
roots = {}
for r in range(64):
    orbit = {sum(((r>>h)&1)<<q.index(tuple(sorted((s[i],s[j]))))
                 for h,(i,j) in enumerate(q)) for s in it.permutations(range(4))}
    if min(orbit)==r: roots[r]=[]
F = {r:np.zeros((n,16,16),dtype=np.int64) for r in roots}
for s in it.permutations(range(6),4):
    x,y = sorted(set(range(6))-set(s))
    for j,m in enumerate(reps):
        r = sum(((m>>bit(s[i],s[k]))&1)<<h for h,(i,k) in enumerate(q))
        if r not in F: continue
        i,k = [sum(((m>>bit(t,u))&1)<<h for h,t in enumerate(s)) for u in (x,y)]
        F[r][j,i,k]+=1
        F[r][j,k,i]+=1
FF = {r:A.reshape(n,256) for r,A in F.items()}
rows = []; names=[]; seen=set()
def coeff(a,b):
    u,v = a[:,None],a[None,:]
    return (840*u*v+21*(u*u+v*v-(2*b+1)*(u+v))+2*b*(b+1)).reshape(256)
def add(r,a,b):
    a=tuple(map(int,a)); b=int(b)
    if (r,a,b) in seen:return
    seen.add((r,a,b)); names.append((r,a,b))
    rows.append(FF[r]@coeff(np.array(a),b))
# A subset of flag labels represents the indicator for an outsider being
# red to a chosen subset of root vertices, or having a given blue degree.
features = []
for s in range(1,16):
    features.append(np.array([int((i&s)==0) for i in range(16)]))
    features.append(np.array([int((i&s)==s) for i in range(16)]))
for k in range(5):features.append(np.array([int(i.bit_count()==k) for i in range(16)]))
features.extend(np.eye(16,dtype=int))
features=list({tuple(a):a for a in features}.values())
rng=np.random.default_rng(116)
best=Fraction(40); start=time.monotonic()
for step in range(150):
    A = np.array(rows,dtype=np.int64).reshape(-1,n)
    scale=np.maximum(1,np.abs(A).max(axis=1)) if len(A) else np.array([])
    z=linprog(e,A_ub=-A/scale[:,None] if len(A) else None,
              b_ub=np.zeros(len(A)) if len(A) else None,A_eq=np.ones((1,n)),b_eq=[1],
              method="highs",options={"time_limit":12})
    if not z.success:
        print(z.message,flush=True);break
    D=10**11
    lam=np.maximum(0,np.rint(-z.ineqlin.marginals*D/scale)).astype(np.int64)
    # Use arbitrary-precision integers for the full column residual.
    residual=e.astype(object)*D
    for j in np.flatnonzero(lam): residual-=int(lam[j])*A[j].astype(object)
    lo=Fraction(20*int(min(residual)),D)
    if step%5==0 or (lo>87 and best<=87):
        print("round",step,"rows",len(A),"checked",str(lo),"floating",20*z.fun,flush=True)
    if lo>best:
        best=lo; cert=[(names[j],int(lam[j])) for j in np.flatnonzero(lam)]
    if lo>90 or time.monotonic()-start>175:break
    # Keep dual-active rows for a manageable master; forgotten cuts may return.
    if len(rows)>1300:
        keep=np.flatnonzero((lam>0)|(z.ineqlin.residual<1e-8))
        if len(keep)>950: keep=np.union1d(np.flatnonzero(lam),keep[-650:])
        rows=[rows[j] for j in keep]; names=[names[j] for j in keep];seen=set(names)
    cuts=[]
    for r,T in FF.items():
        H=(z.x@T).reshape(16,16)
        if H.sum()<1e-10:continue
        H/=H.sum()
        mu=21*H.sum(axis=1)
        V=420*H+np.diag(mu)-np.outer(mu,mu)
        d,U=np.linalg.eigh(V)
        bag={}
        def test(a):
            # sum X=21 allows translation of all coefficients by a constant.
            a=np.asarray(a,dtype=np.int64); a=a-a[0]
            nz=np.flatnonzero(a)
            if not len(nz):return
            if a[nz[0]]<0:a=-a
            b=math.floor(a@mu+1e-10); delta=a@mu-b
            key=(r,tuple(map(int,a)),b)
            if key in seen or key in bag:return
            viol=delta*(1-delta)-a@V@a
            if viol>1e-8:bag[key]=viol/(1+np.var(a))
        for a in features:test(a)
        for h in np.flatnonzero(d<-1e-10)[:5]:
            u=U[:,h]; u/=np.max(abs(u))
            for scale1 in (0.7,1,1.5,2,3,5,8,13):
                test(np.rint(scale1*u))
        # Integer coordinate descent on the affine second moment. Each update
        # is evaluated exactly when the resulting row enters the master.
        if step%2==0:
            for a0 in (features[h] for h in rng.choice(len(features),12,replace=False)):
                a=a0.copy(); b=int(round(a@mu))
                G=420*H+np.diag(mu); g=G@a-(b+0.5)*mu
                for _ in range(15):
                    cand=np.r_[2*g+G.diagonal(),-2*g+G.diagonal()]
                    k=int(np.argmin(cand))
                    if cand[k]>=-1e-8:break
                    j=k%16; sign=1 if k<16 else -1
                    a[j]+=sign;g+=sign*G[:,j]
                    test(a)
        for key,v in sorted(bag.items(),key=lambda z:-z[1])[:9]:
            cuts.append((v,key))
    if not cuts: print("no further cut found",flush=True);break
    for _,(r,a,b) in cuts:add(r,a,b)
print("best exact lower bound",best,flush=True)
if best>87:
    print("dual denominator",D,"(root,a,b),multiplier",cert,flush=True)

# Exact ceiling on what GAP-BLIND permutation-invariant cuts could prove:
# find a real unordered graph at <=90 edges without red K5 or blue K6.
# Its unordered six-law lifts to allowed ordered columns by independently
# moving a missing blue edge onto the AP traversal in each six-set.
# This is not yet a lift for the order-gap-sensitive four-root cuts.
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def block(n,k,cap):
    ij=list(it.combinations(range(n),2)); var={v:i+1 for i,v in enumerate(ij)}
    clauses=[[var[v] for v in it.combinations(s,2)] for s in it.combinations(range(n),k)]
    clauses += [[-var[v] for v in it.combinations(s,2)] for s in it.combinations(range(n),6)]
    for bound in range(cap,cap-5,-1):
        cs=CardEnc.atmost(list(var.values()),bound,top_id=len(ij),encoding=EncType.seqcounter)
        with Solver(name="cadical195",bootstrap_with=clauses+cs.clauses) as sol:
            sol.conf_budget(18000)
            sat=sol.solve_limited()
            if sat is not True:
                print("block",n,"cap",bound,"unsat" if sat is False else "budget",flush=True)
                break
            pos=set(x for x in sol.get_model() if x>0)
            m=sum(1<<i for i in range(len(ij)) if i+1 in pos)
            assert all(any(m>>(var[v]-1)&1 for v in it.combinations(s,2)) for s in it.combinations(range(n),k))
            assert all(not all(m>>(var[v]-1)&1 for v in it.combinations(s,2)) for s in it.combinations(range(n),6))
            print("verified unordered block",n,"blue mask",hex(m),"edges",m.bit_count(),flush=True)
            yield m
for n1,cap in ((12,38),(13,52)):
    list(block(n1,3,cap))
```
