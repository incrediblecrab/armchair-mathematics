```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np

def orbit(v):
    return {v[i:] + v[:i] for i in range(4)}

def proj2(v):
    return (v[0] + v[2], v[1] + v[3])  # twice the fixed-plane coordinates

def cross(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])

def hull2(points):
    s = sorted(set(points))
    def chain(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and cross(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out
    return tuple(chain(s)[:-1] + chain(reversed(s))[:-1])

def collinear(vs):
    if len(vs) <= 2:
        return True
    p, q = vs[:2]
    d = tuple(b-a for a,b in zip(p,q))
    i = next(i for i in range(4) if d[i])
    return all((r[j]-p[j])*d[i] == (r[i]-p[i])*d[j]
               for r in vs[2:] for j in range(4))

def faces(V):
    D = hull2(map(proj2, V))
    vertices, edges, failures = [], [], []
    for p, q in zip(D, D[1:] + D[:1]):
        fiber = [v for v in V if proj2(v) == p]
        if all(x % 2 == 0 for x in p):
            vertices.append((p[0]//2, p[1]//2))
        else:
            vertices.append(None)
            if not collinear(fiber):
                failures.append(("vertex", p, tuple(fiber)))
        dx, dy = q[0]-p[0], q[1]-p[1]
        h = gcd(dx, dy)
        lattice = [(p[0]+j*(dx//h), p[1]+j*(dy//h)) for j in range(h+1)]
        w = next(((a//2,b//2) for a,b in lattice if a%2 == b%2 == 0), None)
        edges.append(w)
        if w is None:
            failures.append(("edge", p, q))
    return D, vertices, edges, failures

@lru_cache(None)
def fours(n):
    return np.array(list(combinations(range(n),4)), dtype=np.int64)

def facets(V):
    X = np.array(V, dtype=np.int64)
    T = X[fours(len(V))]
    a,b,c = (T[:,j,:] - T[:,0,:] for j in (1,2,3))
    def minor(i,j,k):
        return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j])
                - a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i])
                + a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
    N = np.stack((minor(1,2,3), -minor(0,2,3),
                  minor(0,1,3), -minor(0,1,2)), axis=1)
    h = (N*T[:,0,:]).sum(axis=1)
    E = N @ X.T - h[:,None]
    lo, hi = E.min(axis=1), E.max(axis=1)
    keep = (lo != hi) & ((lo == 0) | (hi == 0))
    sign = np.where(hi[keep] == 0, 1, -1)
    H = np.column_stack((N[keep],h[keep])) * sign[:,None]
    H //= np.gcd.reduce(np.abs(H[:,:4]),axis=1)[:,None]
    return set(map(tuple,H.tolist()))

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def run(k):
    z = (0,0,0,0)
    u = (k+1,k,k+1,k)
    reps = set()
    for j in range(k+1):
        for d in product((-1,0,1), repeat=4):
            v = tuple(j+x for x in d)
            if 0 < sum(v) < 4*k+2:
                reps.add(min(orbit(v)))
    reps = sorted(reps)
    orbs = {v: orbit(v) for v in reps}
    base = orbit(u) | {z}
    cases = []
    skipped = 0
    for size in (1,2):
        for extra in combinations(reps,size):
            if all(len(orbs[v]) < 4 for v in extra):
                skipped += 1
                continue
            V = tuple(sorted(base.union(*(orbs[v] for v in extra))))
            D, vw, ew, bad = faces(V)
            cases.append((-vw.count(None),size,extra,V,not bad))
    cases.sort()
    grids, hmasks, gmasks, universe = {}, {}, {}, {}
    for m in (1,2,3):
        n = (k+2)*m+1
        X = np.indices((n,)*4,dtype=np.int64).reshape(4,-1).T - m
        # These bounds hold at every generating point and hence on mP.
        sums = X.sum(axis=1)
        X = X[(X.max(axis=1)-X.min(axis=1) <= 2*m) &
              (sums >= 0) & (sums <= m*(4*k+2))]
        grids[m] = np.ascontiguousarray(X)
        hmasks[m] = bits((X[:,0]==X[:,2]) & (X[:,1]==X[:,3]))
        gmasks[m] = bits(np.all(X==X[:,:1],axis=1))
        universe[m] = (1 << len(X))-1

    @lru_cache(None)
    def halfspace(f,m):
        return bits(grids[m] @ np.array(f[:4],dtype=np.int64) <= m*f[4])

    stats, zeros = Counter(), Counter()
    minima = {}
    best = None
    negative_sample = None
    print("k, orbit reps, full-dimensional parameter choices, skipped:",
          k,len(reps),len(cases),skipped,flush=True)
    for start in range(0,len(cases),40):
        for negex,size,extra,V,valid in cases[start:start+40]:
            F = facets(V)
            L, T = [1], [1]
            for m in (1,2,3):
                mask = universe[m]
                for f in F:
                    mask &= halfspace(f,m)
                L.append(mask.bit_count())
                T.append((mask & hmasks[m]).bit_count())
                assert (mask & gmasks[m]).bit_count() == k*m+m//2+1
            A = (L[2]-5*L[1]+10, L[3]-5*L[2]+10*L[1]-10)
            C = (T[2]-T[1]-2, T[3]-T[2]-2*T[1]+2)
            mult = []
            for a,b,c in zip(A,(k+1,k),C):
                nums = (a+c+2*b,a+c-2*b,a-c)
                assert all(n%4 == 0 for n in nums)
                mult.append(tuple(n//4 for n in nums))  # trivial, sign, each of +/-i
            flat = mult[0]+mult[1]
            stats[("choices",size,valid)] += 1
            if negex:
                stats[("exposed",valid)] += 1
            minima[valid] = tuple(map(min,zip(minima.get(valid,flat),flat)))
            if valid:
                for i,n in enumerate(flat):
                    zeros[i] += n == 0
            info = (extra,L,T,A,C,mult)
            if min(flat) < 0:
                stats[("negative",valid)] += 1
                if negative_sample is None or (valid and not negative_sample[0]):
                    negative_sample = (valid,info,faces(V))
                if valid:
                    print("COUNTEREXAMPLE",k,info,"2D hull, vertex/edge witnesses, failures:",
                          faces(V),flush=True)
                    return True
            if valid and negex:
                score = (flat[1]+flat[4], min(flat[1],flat[4]),size,extra)
                if best is None or score < best[0]:
                    best = (score,info,faces(V))
    print("stats",dict(stats),"minima(validity -> deg2 then deg3)",minima,
          "face-valid zero frequencies",tuple(zeros[i] for i in range(6)))
    print("tight exposed face-valid example (extra,L,T,A,C,multiplicities); face data:",
          None if best is None else best[1:])
    if negative_sample:
        print("negative without face hypothesis:",negative_sample)
    halfspace.cache_clear()
    return False

for k in range(1,5):
    if run(k):
        break
```
