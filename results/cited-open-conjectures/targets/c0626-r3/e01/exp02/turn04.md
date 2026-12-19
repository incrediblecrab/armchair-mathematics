```python
from itertools import product, permutations, combinations
from functools import lru_cache
import numpy as np
from sympy import Matrix

# Try to certify all larger dyadic exponents, not just the next lift.
# For Q=K*q, coarse capacities c give K*c <= fine cap < K*(c+1).
# Any fine omission projects to a coarse omission by doubling/scaling witnesses.
X = list(product(range(2), repeat=3))
M = Matrix([[1]*8] + [[x[i] for x in X] for i in range(3)])
bases = []
for I in combinations(range(8),4):
    J = tuple(j for j in range(8) if j not in I)
    T = M[:,list(I)]
    if abs(T.det()) != 1:
        continue
    C = np.array((T.inv()*M[:,list(J)]).tolist(), dtype=np.int32)
    match = [p for p in permutations(range(4)) if all(abs(C[p[j],j]) == 1 for j in range(4))]
    bases.append((list(I),list(J),C,match))

# An edge j -> i of a matching means that either extreme signed imbalance
# at outside vertex j can be cancelled on every basis row except i.
# On i its coefficient is +/-1. If its magnitude exceeds the corresponding
# deficiency q-1-cap_i, wrap once on i, yielding precisely the target.
# Thus omission bounds the two caps of j by the two deficiencies of i.
# A perfect matching proves total <= 8*(Q-1) for EVERY descendant exponent Q.
def uncertified(P):
    for I,J,C,match in bases:
        if not len(P):
            break
        c = P.reshape(-1,8,2).astype(np.int32)
        edges = np.empty((4,4,len(P)),dtype=bool)
        for j in range(4):
            ok = []
            for r in range(4):
                v = int(C[r,j])
                if v == 0:
                    ok.append(np.ones(len(P),dtype=bool))
                else:
                    # For d_j>0, the cancelling basis value is -v*d_j.
                    b = int(v>0)
                    ok.append((c[:,I[r],b] >= abs(v)*(1+c[:,J[j],0])) &
                              (c[:,I[r],1-b] >= abs(v)*(1+c[:,J[j],1])))
            for i in range(4):
                edges[i,j] = np.logical_and.reduce([ok[r] for r in range(4) if r!=i])
        safe = np.zeros(len(P),dtype=bool)
        for p in match:
            safe |= edges[p[0],0] & edges[p[1],1] & edges[p[2],2] & edges[p[3],3]
        P = P[~safe]
    return P

sym = []
for p in permutations(range(3)):
    for f in X:
        perm = [X.index(tuple(x[p[i]] ^ f[i] for i in range(3))) for x in X]
        for s in range(2):
            sym.append([2*j+(b^s) for j in perm for b in range(2)])
sym = np.array(sym)
ids = np.arange(65536,dtype=np.int32)
pow2 = 1 << np.arange(16,dtype=np.int32)
bits = ((ids[:,None] & pow2)!=0).astype(np.uint8)
weight = bits.sum(axis=1).astype(np.int32)
permid = np.stack([(bits[:,p].T @ np.ones(65536,dtype=np.uint8))[:0]
                   for p in []]) if False else np.array(
                       [bits[:,p].T.T @ pow2 for p in sym], dtype=np.uint16)

@lru_cache(None)
def canonical(stab):
    keep = np.ones(65536,dtype=bool)
    for k in stab:
        keep &= ids <= permid[k]
    return keep

flags = list(product(range(2),repeat=4))
def children(q,c,lower,upper):
    n = 2*int(c.sum())
    if n+16 < lower or n > upper:
        return None
    h = (2*c.astype(np.int32)+1).reshape(8,2)
    w = h.sum(axis=1)+1
    I,J,C,_ = min(bases,key=lambda b: int(np.prod(w[b[1]])))
    e = np.indices(tuple(w[J]),dtype=np.int32).reshape(4,-1).T-h[J,1]
    r = (-e@C.T) % q
    a = e.sum(axis=1)+r.sum(axis=1)
    assert np.all(a%q == 0)
    par = (a//q)%2
    req = np.zeros(len(e),dtype=np.int32)
    for k,j in enumerate(J):
        req |= (e[:,k]==h[j,0]).astype(np.int32) << (2*j)
        req |= (e[:,k]==-h[j,1]).astype(np.int32) << (2*j+1)
    feasible = [r<=h[I,0], q-r<=h[I,1]]
    need = [(r==h[I,0])*pow2[2*np.array(I)],
            (q-r==h[I,1])*pow2[2*np.array(I)+1]]
    hit = np.zeros(65536,dtype=bool)
    for f in flags:
        ok = par == (1^(sum(f)%2))
        for k,b in enumerate(f):
            ok &= feasible[b][:,k]
        if not ok.any():
            continue
        required = req[ok].copy()
        for k,b in enumerate(f):
            required |= need[b][ok,k]
        if (required==0).any():
            return None
        hit[required] = True
    for i in range(16):
        t = hit.reshape(-1,2,1<<i)
        t[:,1] |= t[:,0]
    stab = tuple(np.flatnonzero((c[sym]==c).all(axis=1)))
    use = (~hit) & (weight>=lower-n) & (weight<=upper-n) & canonical(stab)
    if use.any():
        return 2*c+bits[use]

P = np.zeros((1,16),dtype=np.uint8)
for q in (2,4,8,16,32):
    # A critical fine profile has coarse total at least
    # ceil((8*K*q-7 - 16*(K-1))/K) >= 8*q-15.
    lower, upper = 8*q-15, 8*q-7
    chunks = []
    for c in P:
        out = children(q,c,lower,upper)
        if out is not None:
            chunks.append(out)
    P = np.vstack(chunks) if chunks else np.empty((0,16),dtype=np.uint8)
    totals = P.sum(axis=1)
    print("q",q,"unpruned omission orbit counts by total",
          {t:int((totals==t).sum()) for t in range(lower,upper+1)},flush=True)
    if np.any(totals==upper):
        print("critical candidate",P[np.flatnonzero(totals==upper)[0]].tolist())
        break
    P = uncertified(P)
    print("q",q,"orbits without an all-descendants matching certificate:",len(P),
          "first residual",P[0].tolist() if len(P) else None,flush=True)
    if not len(P):
        print("All larger dyadic exponents certified.")
        break
```
