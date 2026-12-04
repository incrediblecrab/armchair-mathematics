```python
from itertools import permutations, combinations
from functools import lru_cache
from math import comb
import numpy as np

# Three regular S3 orbits. A[i,j] is the mask of right multipliers
# sending (i,g) to (j,g*a). Include arcs internal to each orbit.
S = list(permutations(range(3)))
mul = [[S.index(tuple(a[b[t]] for t in range(3))) for b in S] for a in S]
inv = [row.index(0) for row in mul]
elts = [[g for g in range(6) if m >> g & 1] for m in range(64)]
pop = np.array(list(map(len, elts)), dtype=np.int16)
prod = np.zeros((64, 64), dtype=np.int16)
for a in range(64):
    for b in range(64):
        v = 0
        for g in elts[a]:
            for h in elts[b]:
                v |= 1 << mul[g][h]
        prod[a,b] = v

inverse = [sum(1 << inv[g] for g in s) for s in elts]
states = [(a,b) for a in range(64) for b in range(64) if not (inverse[a] & b)]
N = len(states)
assert N == 729
index = {p:i for i,p in enumerate(states)}
F, B = np.array(states, dtype=np.int16).T

# Independent changes of origin in the three fibers:
# A[i,j] becomes h[i] * A[i,j] * h[j]^{-1}.
actions = np.empty((6,6,N), dtype=np.int16)
for h in range(6):
    for k in range(6):
        f = prod[prod[1 << h], 1 << inv[k]]
        b = prod[prod[1 << k], 1 << inv[h]]
        actions[h,k] = [index[int(f[a]),int(b[c])] for a,c in states]

@lru_cache(None)
def orbits(H,K):
    maps = np.stack([actions[h,k] for h in H for k in K])
    result = []
    for p in np.unique(maps.min(axis=0)):
        size = len(np.unique(maps[:,p]))
        proj = tuple(h for h in H if any(actions[h,k,p] == p for k in K))
        result.append((int(p), size, proj))
    assert sum(s for _,s,_ in result) == N
    return result

eye = np.eye(3, dtype=np.int16)

def test(Q):
    # Q = 2*|first| - |first union second|, by target orbit.
    # Discard only with an actual nonzero y >= 0 satisfying y^T Q <= 0.
    idx = np.flatnonzero((Q > 0).any(axis=2).all(axis=1))
    C = Q[idx]
    near = None
    if len(idx):
        # Also retain a concrete boundary template with positive right
        # and left null vectors, choosing large primitive kernel weights.
        x = np.cross(C[:,0,:], C[:,1,:])
        y = np.cross(C[:,:,0], C[:,:,1])
        eq = np.einsum("ni,ni->n", x, C[:,2,:]) == 0
        def definite(v):
            return (v > 0).all(1) | (v < 0).all(1)
        z = np.flatnonzero(eq & definite(x) & definite(y))
        if len(z):
            x, y = np.abs(x[z]), np.abs(y[z])
            x //= np.gcd.reduce(x, axis=1)[:,None]
            y //= np.gcd.reduce(y, axis=1)[:,None]
            scores = x.sum(1) + y.sum(1)
            k = int(scores.argmax())
            pos = int(idx[z[k]])
            assert (Q[pos] @ x[k] == 0).all() and (y[k] @ Q[pos] == 0).all()
            near = (int(scores[k]), pos, x[k].tolist(), y[k].tolist())

    for v in [(1,1,1), (1,1,0), (1,0,1), (0,1,1)]:
        if not len(idx):
            break
        keep = (np.einsum("i,nij->nj", np.array(v,dtype=np.int16), C) > 0).any(1)
        idx, C = idx[keep], C[keep]

    for a,b in combinations(range(6),2):
        if not len(idx):
            break
        if b < 3:
            continue
        def normal(i):
            return eye[i] if i < 3 else C[:,:,i-3]
        y = np.cross(normal(a), normal(b))
        d = np.einsum("ni,nij->nj", y, C)
        # |C_ij| <= 6, |y_i| <= 72, |d_j| <= 1296: int16 is exact.
        cert = ((y >= 0).all(1) & (d <= 0).all(1)) | ((y <= 0).all(1) & (d >= 0).all(1))
        keep = ~(cert & (y != 0).any(1))
        idx, C = idx[keep], C[keep]
    return idx, near

def witness(A,Q):
    # Recover strict integer weights and independently verify on vertices.
    R = np.vstack([np.eye(3,dtype=np.int64), Q.astype(np.int64)])
    x = np.zeros(3,dtype=np.int64)
    for a,b in combinations(R,2):
        t = np.cross(a,b)
        for u in (t,-t):
            if (R @ u >= 0).all():
                x += u
    assert (R @ x > 0).all(), (A,Q)
    x //= np.gcd.reduce(x)
    rows = [{6*j + mul[g][a] for j in range(3) for a in elts[A[i][j]]}
            for i in range(3) for g in range(6)]
    gaps = []
    for v,U in enumerate(rows):
        assert v not in U and all(v not in rows[u] for u in U)
        T = set().union(*(rows[u] for u in U)) - U - {v}
        gaps.append(sum(int(x[u//6]) for u in U) - sum(int(x[u//6]) for u in T))
    assert min(gaps) > 0
    print("STRICT WITNESS: permutations, masks, weights, vertex gaps", S,A,x.tolist(),gaps,flush=True)

G = tuple(range(6))
r = next(g for g in G if inv[g] != g)
Z = tuple(h for h in G if mul[h][r] == mul[r][h])
assert len(Z) == 3
best = None
total = 0
for k in range(4):
    # Internal masks are empty or one of the two conjugate 3-cycles.
    # Permute fibers and conjugate independently to normalize them.
    diag = [0]*(3-k) + [1 << r]*k
    H = [Z if d else G for d in diag]
    actual = covered = 0
    for p,sp,H0 in orbits(H[0],H[1]):
        # After fixing pair 01, the action on pair 02 is exactly H0 x H[2].
        reps = orbits(H0,H[2])
        for start in range(0,len(reps),64):
            block = reps[start:start+64]
            t = np.array([i for i,_,_ in block],dtype=int)
            m = len(t)
            A = [[diag[0], B.dtype.type(F[p]), F[t,None]],
                 [B[p], diag[1], F[None,:]],
                 [B[t,None], B[None,:], diag[2]]]
            Q = np.empty((m,N,3,3),dtype=np.int16)
            for i in range(3):
                for j in range(3):
                    a = A[i][j]
                    reach = a
                    for h in range(3):
                        reach = reach | prod[A[i][h], A[h][j]]
                    Q[:,:,i,j] = 2*pop[a] - pop[reach]
            Q = Q.reshape(-1,3,3)
            def decode(pos):
                u,v = divmod(int(pos),N)
                return [[int(np.broadcast_to(a,(m,N))[u,v]) for a in row] for row in A]
            pending, near = test(Q)
            if len(pending):
                pos = int(pending[0])
                witness(decode(pos), Q[pos])
                raise SystemExit
            if near is not None and (best is None or near[0] > best[0]):
                score,pos,x,y = near
                best = (score,decode(pos),Q[pos].tolist(),x,y)
            actual += m*N
            covered += sp*sum(s for _,s,_ in block)*N
    assert covered == N**3
    labeled = covered*comb(3,k)*2**k
    total += labeled
    print("nonempty internal masks:",k,"tested:",actual,"labeled covered:",labeled,flush=True)
assert total == 3**21
print("All",total,"labeled templates excluded by integer left certificates.")
print("Boundary example (score, masks, Q, right kernel, left kernel):",best)
```
