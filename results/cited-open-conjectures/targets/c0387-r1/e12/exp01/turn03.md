```python
from itertools import product, permutations
from functools import lru_cache
from math import comb, prod
import numpy as np

def faces(q):
    return [tuple(2*i+b for i,b in zip(I,B)) for o in range(q)
            for I in [tuple(i for i in range(q) if i != o)]
            for B in product(range(2),repeat=q-1)]

def positive_gamma(q, A):
    # Split each core pair into low b_i and gap c_i. Average the two
    # orientations with weight 1/2 at c_i=0. u=k-sum_i(b_i+c_i).
    # D=(X^2-1)d/dX. Each attachment chooses one operator:
    # (D+X) on u or b_omit, or D on an eligible gap c_i.
    n = len(A)
    s = q+n
    # Encode gamma polynomials at B. Before division by 2^(q+n)
    # their final coefficient sum is <= bound (each step costs <=2+4*w).
    bound = 2**q * prod(2+4*w for w in range(q,s))
    B = 1 << bound.bit_length()
    def series(initial_weight, add_X):
        a = [1]
        vals = [1]
        for j in range(n):
            w = initial_weight+j
            b = [0]*((w+1)//2+1)
            for r,v in enumerate(a):
                b[r] += (2*r+add_X)*v
                if w>2*r:
                    b[r+1] += 4*(w-2*r)*v
            a = b
            vals.append(sum(v*B**r for r,v in enumerate(a)))
        return vals
    P = series(0,1)  # (D+X)^m 1
    Q = series(1,0)  # D^m X
    F = faces(q)
    N = 1<<n
    size = [j.bit_count() for j in range(N)]
    dp = [1]+[0]*(N-1)
    for i in range(q):
        bit = [sum(1<<j for j,f in enumerate(A) if 2*i+b in F[f])
               for b in (0,1)]
        omit = (N-1) ^ (bit[0]|bit[1])
        K = [0]*N
        for S in range(N):
            # All non-omitting faces assigned to this gap must select
            # the same low vertex. Any subset of omitting faces may
            # use b_i rather than the gap.
            orientations = int(not (S&bit[0]))+int(not (S&bit[1]))
            a = size[S&omit]
            K[S] = orientations*sum(comb(a,j)*P[j]*Q[size[S]-j]
                                    for j in range(a+1))
        nxt = [0]*N
        for S in range(N):
            v = dp[S]*K[0]
            T = S
            while T:
                v += dp[S^T]*K[T]
                T = (T-1)&S
            nxt[S] = v
        dp = nxt
    v = sum(x*P[n-size[S]] for S,x in enumerate(dp))
    g = []
    for _ in range(s//2+1):
        v,a = divmod(v,B)
        a,rem = divmod(a,2**s)
        assert not rem
        g.append(a)
    assert v == 0
    return tuple(g)

@lru_cache(None)
def rows(q,k):
    if not q:
        return [()]
    return [(u,v)+r for j in range(k+1)
            for u,v in ([(j,v) for v in range(j+1)]+[(u,j) for u in range(j)])
            for r in rows(q-1,k-j)]

@lru_cache(None)
def weights(q,k):
    X = np.array(rows(q,k),dtype=np.int64)
    return np.array([k+1-X[:,f].sum(axis=1) for f in faces(q)])

def direct(q,A):
    n = len(A)
    d,s = 2*q+n,q+n
    L,g = [],[]
    for k in range(s//2+1):
        W = weights(q,k)
        safe = W.shape[1]*(k+1)**n < 2**63
        v = np.ones(W.shape[1],dtype=np.int64 if safe else object)
        for f in A:
            v *= W[f]
        L.append(int(v.sum()))
        h = sum((-1)**j*comb(d+1,j)*L[k-j] for j in range(k+1))
        g.append(h-sum(comb(s-2*a,k-a)*x for a,x in enumerate(g)))
    return tuple(g)

def check(q,A):
    g = positive_gamma(q,A)
    assert g == direct(q,A), (q,A,g,direct(q,A))
    deg = min(len(A),(q+len(A))//2)
    assert all(v>0 for v in g[:deg+1]) and not any(g[deg+1:])
    return g

for q,cap,binary in [(3,12,True),(4,5,False)]:
    F = faces(q)
    idx = {f:i for i,f in enumerate(F)}
    group = []
    for p in permutations(range(q)):
        for b in product(range(2),repeat=q):
            V = [2*p[i]+(a^b[i]) for i in range(q) for a in range(2)]
            group.append([idx[tuple(sorted(V[v] for v in f))] for f in F])
    reps = [()]
    totals = [0,0]
    for n in range(cap+1):
        pending = ({tuple(sorted(a+(j,))) for a in reps for j in range(len(F))
                    if not binary or j not in a} if n else {()})
        reps = []
        mass = 0
        while pending:
            A = pending.pop()
            orbit = {tuple(sorted(p[j] for j in A)) for p in group}
            pending.difference_update(orbit)
            A = min(orbit)
            check(q,A)
            reps.append(A)
            mass += len(orbit)
        assert mass == (comb(len(F),n) if binary else comb(len(F)+n-1,n))
        totals[0] += len(reps)
        totals[1] += mass
    print("Two exact methods agree, including predicted strict support: q,orbits,labeled",q,*totals,flush=True)

for q,A in [(3,(0,0,1,4,4,6,9,10,11)),
            (4,(0,0,0,7,9,9,16,19,24,31,31)),
            (4,(0,1,4,7,9,14,16,18,23,24,29,31))]:
    print("Mixed-omission stress check:",q,A,check(q,A),flush=True)
```
