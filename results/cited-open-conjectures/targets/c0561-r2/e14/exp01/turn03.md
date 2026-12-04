```python
from itertools import product, permutations
from functools import reduce
from operator import and_, or_
from math import comb, prod
from collections import Counter
from time import monotonic
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

start = monotonic()
c = (4,3,3,3,2)
def box(b): return product(*(range(v+1) for v in b))
P = list(box(c))
idx = {x:i for i,x in enumerate(P)}
N = len(P)
ALL = (1<<N)-1
X = np.array(P, dtype=np.int16)
def mask(ids): return sum(1<<int(i) for i in ids)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def vec(m):
    return np.unpackbits(np.frombuffer(m.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:N].astype(np.int64)
def C(n,k): return comb(n,k) if 0 <= k <= n else 0
def coeff(s,x): return prod(C(a-2*q,k-q) for a,q,k in zip(c,s,x))
W = np.array([coeff((0,)*5,x) for x in P],dtype=np.int64)
comp = [mask(np.flatnonzero(np.all(X>=x,axis=1)|np.all(X<=x,axis=1))) for x in X]
S = [s for s in box(tuple(a//2 for a in c)) if 2<=sum(s)<=5]
V = np.array([[coeff(s,x) for x in P] for s in S],dtype=np.int64)
B = np.array([comb(15-2*sum(s),6-sum(s)) for s in S],dtype=np.int64)
rank = X.sum(axis=1)
assert all(np.array_equal(V[:,rank==k].sum(axis=1),B) for k in (6,9))

def center(s):
    rem = tuple(a-2*q for a,q in zip(c,s))
    ids = list(bits(mask(np.flatnonzero(np.all((X>=s)&(X<=np.array(c)-s),axis=1)))))
    z = [tuple(k-q for k,q in zip(P[i],s)) for i in ids]
    probes = [p for p in box(rem) if sum(p)==2]
    targets = [(1<<prod(v+1 for v in p))-1 for p in probes]
    hits = [[sum(1<<j for j,t in enumerate(box(p))
                 if all(0<=a-b<=h-g for a,b,h,g in zip(y,t,rem,p)))
             for p in probes] for y in z]
    out = []
    def visit(av,f,m,w):
        out.append(f)
        while av:
            b = av&-av; av ^= b; j = b.bit_length()-1
            g = [a|h for a,h in zip(m,hits[j])]
            ww = w+coeff(s,P[ids[j]])
            if ww<=5 and all(a!=h for a,h in zip(g,targets)):
                v = sum(1<<k for k in bits(av) if not ((comp[ids[j]]>>ids[k])&1))
                visit(v,f|(1<<ids[j]),g,ww)
    visit((1<<len(ids))-1,0,[0]*len(probes),0)
    maximal = [f for f in out if not any(f!=g and (f&g)==f for g in out)]
    return mask(ids),out,maximal

centers = {s:center(s) for s in S if sum(s)==5}
central = (1,1,1,1,1)
region,opts,_ = centers[central]
print("profiles",N,"overlapping contraction inequalities",Counter(map(sum,S)),
      "center options (all,maximal)",[(s,len(o),len(m)) for s,(_,o,m) in centers.items()],flush=True)

# x_v + y_predecessor <= y_v, 0 <= y <= 1, enforces all chain inequalities.
rr=[]; cc=[]; dd=[]; rhs=[]
def row(terms,b):
    j=len(rhs); rhs.append(b)
    for k,v in terms: rr.append(j); cc.append(k); dd.append(v)
for i,x in enumerate(P):
    pred=[idx[x[:j]+(v-1,)+x[j+1:]] for j,v in enumerate(x) if v]
    for h in pred or [None]:
        row([(i,1),(N+i,-1)]+([] if h is None else [(N+h,1)]),0)
for v,b in zip(V,B):
    row(((int(i),int(v[i])) for i in np.flatnonzero(v)),int(b))
# Each feasible selection inside a five-pair center is contained in some
# enumerated maximal option. Allow mixtures for an upper-bound relaxation.
nvar=2*N
for R,_,maximal in centers.values():
    cols=list(range(nvar,nvar+len(maximal))); nvar+=len(maximal)
    row([(j,1) for j in cols],1)
    for i in bits(R):
        row([(i,1)]+[(j,-1) for j,g in zip(cols,maximal) if (g>>i)&1],0)
A=sparse.csr_matrix((dd,(rr,cc)),shape=(len(rhs),nvar),dtype=np.int64)
rhs=np.array(rhs,dtype=np.int64)
obj=np.zeros(nvar,dtype=np.int64); obj[:N]=W
D=10**6
def bound(f,av):
    lo=np.zeros(nvar,dtype=np.int64); hi=np.ones(nvar,dtype=np.int64)
    lo[:N]=vec(f); hi[:N]=vec(av)
    assert np.all(lo<=hi)
    res=linprog(-obj,A_ub=A,b_ub=rhs,bounds=np.column_stack((lo,hi)),method="highs")
    assert res.success,res.message
    lam=np.maximum(0,np.rint(-res.ineqlin.marginals*D)).astype(np.int64)
    red=D*obj-A.T@lam
    num=int(lam@rhs+np.maximum(red,0)@hi+np.minimum(red,0)@lo)
    return num//D,num,res.x[:N]

intervals=[]
for j,a in enumerate(c):
    intervals.append({(l,h):mask(np.flatnonzero((X[:,j]>=l)&(X[:,j]<=h)))
                      for l in range(a+1) for h in range(l,a+1)})
probes=[p for p in P if sum(p)==7]
TR=[[reduce(and_,(I[v,v+a-b] for I,v,a,b in zip(intervals,t,c,p))) for t in box(p)]
    for p in probes]
def shattered(f): return [i for i,T in enumerate(TR) if all(f&t for t in T)]
def check_solution(z):
    if np.max(np.abs(z-np.rint(z)))>1e-7: return
    f=mask(np.flatnonzero(z>0.5)); weight=sum(int(W[i]) for i in bits(f))
    assert all(comp[i]&f==1<<i for i in bits(f))
    if weight>=5006 and not shattered(f):
        print("COUNTEREXAMPLE",weight,[P[i] for i in bits(f)],flush=True)
        for p,T in zip(probes,TR):
            print(p,next(t for t,h in zip(box(p),T) if not h&f))
        raise SystemExit
def fix(av,R,g):
    return (av&~(R|reduce(or_,(comp[i] for i in bits(g)),0)))|g

maps=[]
for pm in permutations((1,2,3)):
    for flip in range(2):
        def trans(x):
            y=(x[0],*(x[j] for j in pm),x[4])
            return tuple(a-v for a,v in zip(c,y)) if flip else y
        maps.append([idx[trans(x)] for x in P])
def orbit(g): return {mask(pm[i] for i in bits(g)) for pm in maps}

ub,num,z=bound(0,ALL)
print("global upper bound with center hulls",ub,"exact numerator/denominator",num,D,flush=True)
check_solution(z)
if ub>=5006:
    visited=set(); alive=[]; counts=Counter(); nroots=0
    for g in opts:
        if g in visited: continue
        O=orbit(g); visited.update(O); nroots+=1
        if shattered(g):
            counts[g.bit_count(),"forced shattering"]+=len(O)
            continue
        av=fix(ALL,region,g)
        ub,num,z=bound(g,av)
        check_solution(z)
        counts[g.bit_count(),"open" if ub>=5006 else "closed"]+=len(O)
        if ub>=5006:
            alive.append((list(bits(g)),len(O),ub,int(np.sum((z>1e-7)&(z<1-1e-7)))))
    assert len(visited)==len(opts)
    print("first center orbit count",nroots,"labeled counts",sorted(counts.items()))
    print("open roots (lexicographic profile indices, orbit size, integer upper bound, fractional profiles):",alive)
print("seconds",round(monotonic()-start,2),flush=True)
```
