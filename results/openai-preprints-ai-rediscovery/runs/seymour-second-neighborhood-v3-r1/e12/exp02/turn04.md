```python
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Q
from collections import Counter
import time

rng = np.random.default_rng(20261204)
def signed(A):
    return A - ((A @ A > 0) & (A == 0)).astype(int)
def strong(A):
    U = (np.eye(len(A), dtype=int) + A) > 0
    for _ in range((len(A)-1).bit_length()):
        U = U @ U
    return U.all()
def rat(x):
    return np.array([Q(float(v)).limit_denominator(100000) for v in x], dtype=object)
def fmt(x):
    return tuple(map(str,x))

counts = Counter()
best = {}
start = time.monotonic()
for it in range(50000):
    if time.monotonic() - start > 235:
        break
    n = int(rng.integers(4,11))  # H has vertices 0,...,n-1; the root is n
    p = rng.uniform(.48,1)
    U = np.triu(rng.random((n,n)) < p,1)
    R = np.triu(rng.random((n,n)) < .5,1)
    A = ((U & R) | (U & ~R).T).astype(int)
    if not strong(A):
        continue
    D = rng.random(n) < rng.uniform(.35,.85)
    if D.all() or D.sum() < 2:
        continue
    O = (~D) & (rng.random(n) < .55)
    if not O.any():
        O[rng.choice(np.flatnonzero(~D))] = True
    Dint = A * D[:,None] * D[None,:]
    tails, heads = np.nonzero(Dint)
    m = len(tails)
    if not m:
        continue
    G = np.zeros((n+1,n+1),int)
    G[:n,:n],G[:n,n],G[n,:n] = A,D,O
    M,N = signed(G),signed(A)
    c = M[:n,n]
    assert np.array_equal(c, D.astype(int) - (~D & (A @ D.astype(int) > 0)))
    # Require the normalizer to be positive on EVERY nonzero deletion dual.
    sep = linprog(np.ones(n+1), A_ub=-np.column_stack((N,c)),
                  b_ub=-np.ones(n), method="highs")
    if not sep.success:
        continue
    out = np.eye(n,dtype=int)[:,tails]
    inc = np.eye(n,dtype=int)[:,heads]
    B = np.block([[N.T, np.zeros((n,m),int)],
                  [-np.eye(n,dtype=int),out],[-np.eye(n,dtype=int),inc]])
    eq = np.r_[c,np.zeros(m,int)]
    obj = np.r_[np.zeros(n,int),-np.ones(m,int)]
    lp = linprog(obj,A_ub=B,b_ub=np.zeros(3*n),A_eq=eq[None,:],b_eq=[1],method="highs")
    if not lp.success:
        counts["status "+str(lp.status)] += 1
        continue
    below = -lp.fun < 1-1e-8
    counts["matching obstruction" if below else "unit match"] += 1
    # w=ones*w_d+(s,0), w_d>=1, s>=0; require all rows except d strict.
    W = np.column_stack((M[:n,:n],M[:n].sum(axis=1)))
    partial = linprog(np.ones(n+1), A_ub=-W,b_ub=-np.ones(n),
                      bounds=[(0,None)]*n+[(1,None)],method="highs")
    interior = bool(np.all(Dint.sum(0)[D]>0) and np.all(Dint.sum(1)[D]>0))
    key = below,partial.success
    if key not in best or (interior,below and -lp.fun>1e-8,-n,-m) > best[key][0]:
        y,f = np.split(rat(lp.x),[n])
        assert all(y>=0) and all(f>=0) and all(N.T@y<=0) and c@y==1
        assert all(out@f<=y) and all(inc@f<=y)
        z,a,b = np.split(-rat(lp.ineqlin.marginals),[n,2*n])
        lam = -rat(lp.eqlin.marginals)[0]
        assert all(z>=0) and all(a>=0) and all(b>=0)
        assert all(N@z+lam*c >= a+b) and all(a[tails]+b[heads]>=1)
        assert lam==sum(f)
        sepq=rat(sep.x)
        assert all(sepq>=0) and all(N@sepq[:n]+c*sepq[n]>=1)
        w=None
        if partial.success:
            s=rat(partial.x)
            w=np.r_[s[:n]+s[n],s[n]]
            assert min(w)==w[-1] and min(M[:n]@w)>=1
        best[key] = ((interior,below and -lp.fun>1e-8,-n,-m),
             dict(n=n,arcs=list(zip(*A.nonzero())),D=np.flatnonzero(D).tolist(),
                  O=np.flatnonzero(O).tolist(),T=np.flatnonzero(c<0).tolist(),
                  mass=str(lam), y=fmt(y),flow=[(int(i),int(j),str(t)) for i,j,t in zip(tails,heads,f) if t],
                  certificate=(fmt(z),fmt(a),fmt(b)),separator=fmt(sepq),
                  w=None if w is None else fmt(w)))
print("Screened",it+1,"random draws; LP discovery counts:",counts)
for key,(_,res) in sorted(best.items()):
    print("obstructed, partial-strict-with-minimum-root =",key,res)
```
