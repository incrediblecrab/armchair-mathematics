```python
import itertools, numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
import networkx as nx

# Original four/five-vertex core must strictly separate all six proper cones.
# Attach a one-way exterior cycle, whose vertices point to subsets of the core.
# Solve for a stationary circulation of successive subset types.  Demand zero
# aggregate cost at every restored core column, also zero exterior cost with
# all H deleted, but a strictly positive exposed head in every proper deletion.
def mat(A):
    return A-((A@A>0)&(A==0)).astype(int)
def proper(A):
    n=len(A); M=mat(A)
    Ds=[[i for i in range(n) if i>=3 or (t>>i)&1] for t in range(1,7)]
    offsets=np.cumsum([3]+[len(D) for D in Ds])
    Z=np.zeros((offsets[-1]-3,offsets[-1]),int)
    for k,D in enumerate(Ds):
        a,b=offsets[k:k+2]
        Z[a-3:b-3,:3]=M[D,:3]
        Z[a-3:b-3,a:b]=mat(A[np.ix_(D,D)])
    g=linprog(np.ones(Z.shape[1]),A_ub=-Z,b_ub=-np.ones(len(Z)),method='highs')
    return g.x if g.success else None

def synth(A):
    n=len(A); N=1<<n
    bits=np.array([[(s>>i)&1 for i in range(n)] for s in range(N)])
    def rows(t):
        kept=np.array([j>=3 or (t>>j)&1 for j in range(n)],int)
        hit=(bits*kept)@A>0
        # row[s,s',j] = cycle vertex's signed coefficient at retained column j
        return (bits[:,None,:]-((bits[:,None,:]==0)&
                         (hit[:,None,:]|(bits[None,:,:]>0)))).reshape(-1,n)
    full=rows(7); bare=rows(0)
    allow=(full[:,3:]==bare[:,3:]).all(axis=1)
    src,dst=np.where(allow.reshape(N,N))
    inc=np.eye(N)[src]-np.eye(N)[dst]
    eq=np.vstack((inc.T,full[allow].T,np.ones(len(src))))
    B=np.array([rows(7^(1<<((h-1)%3)))[allow,h] for h in range(3)])
    # Try sparse connected extreme points; if disconnected, mix in connectors.
    rng=np.random.default_rng(42)
    for rep in range(5):
        g=linprog(rng.random(len(src)),A_eq=eq,b_eq=np.r_[np.zeros(N+n),1],
                  A_ub=-B,b_ub=-np.ones(3)/35,method='highs')
        if not g.success: return None
        active=np.where(g.x>1e-8)[0]
        dig=nx.DiGraph()
        dig.add_edges_from((src[k],dst[k]) for k in active)
        if not nx.is_strongly_connected(dig): continue
        vals=[Fraction(float(g.x[k])).limit_denominator(10000) for k in active]
        den=lcm(*(v.denominator for v in vals))
        w=np.array([int(v*den) for v in vals])
        assert (inc[active].astype(int).T@w==0).all()
        assert (full[allow][active].T@w==0).all() and (B[:,active]@w>0).all()
        return [(int(src[k]),int(dst[k]),int(x)) for k,x in zip(active,w)],B[:,active]@w
    return None

def run():
    for n in (4,5):
        pairs=[(i,j) for i in range(n) for j in range(max(3,i+1),n)]
        for z in itertools.product(range(3),repeat=len(pairs)):
            A=np.zeros((n,n),int)
            A[[0,1,2],[1,2,0]]=1
            for (i,j),q in zip(pairs,z):
                if q==1: A[i,j]=1
                elif q==2: A[j,i]=1
            if not nx.is_strongly_connected(nx.from_numpy_array(A,create_using=nx.DiGraph)): continue
            cert=proper(A)
            if cert is None: continue
            ans=synth(A)
            if ans is not None:
                print("core",n, list(zip(*A.nonzero())))
                print("proper separator [prices,local multipliers by retained mask]",cert.tolist())
                print("cycle transition multiplicities and exposed head totals",ans)
                return
        print("no example at core size",n,flush=True)
run()
```
