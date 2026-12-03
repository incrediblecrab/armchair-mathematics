```python
import itertools as it
import math
import numpy as np
from scipy.optimize import minimize

# In y_j=z*x_j, event i requires all of block i negative. On each
# outgoing tournament arc i->j, require either that j be mixed (M)
# or that j not be all negative (N). Events are pairwise disjoint.
# Flip z on their union. Permit different sizes and weights per block.
def tournaments(r):
    edges = list(it.combinations(range(r),2))
    perms = list(it.permutations(range(r)))
    seen = set()
    for bits in range(1<<len(edges)):
        if bits in seen: continue
        E = [(b,a) if bits>>k&1 else (a,b) for k,(a,b) in enumerate(edges)]
        for p in perms:
            seen.add(sum(1<<edges.index(tuple(sorted((p[a],p[b]))))
                         for a,b in E if p[a]>p[b]))
        yield E

def run(r, sizes, all_modes):
    K = np.array(list(it.product(sizes,repeat=r)),dtype=int)
    batch = len(K)
    q = 2.0**(-K)
    total = undecided = 0
    best = (-1,None)
    topdual = -1
    wins = []
    for E in tournaments(r):
        for mode in (range(1<<len(E)) if all_modes else [0]):
            arcs = [(a,b,(mode>>k)&1) for k,(a,b) in enumerate(E)]
            P = q.copy()
            for a,b,m in arcs:
                P[:,a] *= 1-q[:,b]*(1 if m else 2)
            B = 2*P.copy()
            for a,b,m in arcs:
                if m: B[:,b] -= 2*P[:,a]*q[:,b]/(1-q[:,b])
            B = np.abs(np.column_stack((1-2*P.sum(axis=1),K*B)))
            rows = []
            for a in range(r):
                base = np.zeros((batch,r+1),dtype=np.int8)
                base[:,a+1] = K[:,a]
                directional = [a]
                for aa,b,m in arcs:
                    if aa==a:
                        base[:,b+1] = K[:,b] if m else 2*(K[:,b]//2)
                        if m: directional.append(b)
                # The full product carries z iff its y-degree is even.
                even = base.sum(axis=1)%2==0
                base[:,0] = even
                rows.append(base)
                for b in directional:
                    row = base.copy()
                    row[:,0] = 1
                    row[:,b+1] -= ~even
                    rows.append(row)
            M = np.stack(rows,axis=1)
            # M can be a strict overestimate if terms from distinct events
            # cancel. A win for these sufficient constraints is genuine.
            T = M.shape[1]
            C = M.sum(axis=1).astype(float)
            full = np.arange(batch)
            upper = T*((B*B)/C).sum(axis=1)
            for k in range(45):
                scores = np.einsum('brj,bj->br',M,(B/C)**2)
                C += M[full,scores.argmax(axis=1)]
                T += 1
                upper = np.minimum(upper,T*((B*B)/C).sum(axis=1))
            topdual = max(topdual,float(upper.max()))
            total += batch
            # Also optimize the most interesting low-arity candidates
            # with nonnegligible flip mass, even if dual-pruned.
            rank = np.where(P.sum(axis=1)>=0.12,upper,-1)
            take = np.union1d(np.flatnonzero(upper>0.999999999),
                              np.argsort(rank)[-2:] if r<=4 else [])
            for idx in take.astype(int):
                b, m = B[idx], M[idx].astype(float)
                m = np.unique(m,axis=0)
                m = np.array([s for s in m if not np.any(
                    np.all(m>=s,axis=1) & np.any(m>s,axis=1))])
                sol = minimize(lambda x:-b@x,np.full(r+1,1/math.sqrt(max(m.sum(axis=1)))),
                    jac=lambda x:-b,bounds=[(0,1)]*(r+1),
                    constraints=[dict(type='ineq',fun=lambda x:1-m@(x*x),
                                      jac=lambda x:-2*m*x)],method='SLSQP',
                    options={'ftol':1e-12,'maxiter':100})
                x = sol.x/math.sqrt(max(1,max(m@(sol.x**2))))
                val = b@x
                rec = (list(map(int,K[idx])),arcs,tuple(b.round(6)),tuple(x.round(6)))
                if val>best[0] and P[idx].sum()>=0.12: best = (val,rec)
                if val>1+1e-8: wins.append((val,rec))
                if upper[idx]>=1: undecided+=1
    print("r",r,"models",total,"largest numerical squared dual upper",topdual,
          "dual unpruned",undecided,"best sampled with flip mass >= .12",best,
          "wins",sorted(wins,reverse=True)[:2],flush=True)

run(3,[2,3,4,5,6,7,9],True)
run(4,[2,3,4,5,7],True)
run(5,[2,3,4,5,7],False)
```
