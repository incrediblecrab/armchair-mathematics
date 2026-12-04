```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np
from scipy.spatial import ConvexHull

# All coordinates are doubled. The two fixed lattices are 2 Z^2.
# Gluing rank 1: a=b mod 2 with a_y=b_y=0 mod 2.
# Gluing rank 2: a=b mod 2, without the second restriction.
Z = (0, 0)
SIGNS = tuple(product((1, -1), repeat=2))

def neg(p):
    return tuple(-x for x in p)

def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def hull(points):
    pts = sorted(set(points))
    def chain(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and cross(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out
    return tuple(chain(pts)[:-1] + chain(reversed(pts))[:-1])

def parity(p):
    return tuple(x % 2 for x in p)

def edge_witness(a, b):
    dx, dy = b[0]-a[0], b[1]-a[1]
    n = gcd(abs(dx), abs(dy))
    # Parity repeats after at most two steps down the primitive edge.
    for j in (0, 1):
        p = (a[0]+j*(dx//n), a[1]+j*(dy//n))
        if parity(p) == Z:
            return p
    return None

def catalog(r, radius):
    pos = [p for p in product(range(-radius, radius+1), repeat=2)
           if p > Z and (r == 2 or p[1] % 2 == 0)]
    polys = set()
    for mask in range(1, 1 << len(pos)):
        half = [p for i,p in enumerate(pos) if mask >> i & 1]
        P = hull(half + [neg(p) for p in half])
        if len(P) < 4 or not any(parity(p) != Z for p in P):
            continue
        if not all(edge_witness(P[i-1], p) is not None for i,p in enumerate(P)):
            continue
        # Independent sign changes in either slice preserve both gluing models.
        key = min(hull((s*x,t*y) for x,y in P) for s,t in SIGNS)
        polys.add(key)
    return sorted(polys)

@lru_cache(None)
def pts(P, m, r):
    R = m*max(abs(v) for p in P for v in p)
    Q = tuple((m*x, m*y) for x,y in P)
    return tuple(p for p in product(range(-R, R+1), repeat=2)
                 if p >= Z and (r == 2 or p[1] % 2 == 0)
                 and all(cross(Q[i-1], q, p) >= 0 for i,q in enumerate(Q)))

def orbits(A, B, r):
    a0 = [a for a in A if a > Z]
    b0 = [b for b in B if b > Z]
    af = [a for a in a0 if parity(a) != Z]
    bf = [b for b in b0 if parity(b) != Z]
    pure = {(a,Z) for a in a0 if parity(a) == Z} | {(Z,b) for b in b0 if parity(b) == Z}
    choices = [[(a,b) for b in pts(B,1,r) if parity(a) == parity(b)] for a in af]
    choices += [[(a,b) for a in pts(A,1,r) if parity(a) == parity(b)] for b in bf]
    if not all(choices):
        return
    seen = set()
    for chosen in product(*choices):
        S = pure | set(chosen)
        fibers = [[b for a,b in S if a == v] for v in af]
        fibers += [[a for a,b in S if b == v] for v in bf]
        if any(any(cross(Z, F[0], w) for w in F[1:]) for F in fibers):
            continue
        # The fiber is a symmetric segment. Drop any named generator strictly
        # inside a longer such segment; this does not change the hull.
        key = tuple(sorted((a,b) for a,b in S if not any(
            (a == c and cross(Z,b,d) == 0 and b < d) or
            (b == d and cross(Z,a,c) == 0 and a < c)
            for c,d in S)))
        if key not in seen:
            seen.add(key)
            yield key

def grid(A,B,m,r):
    pairs = [(a,b) for a in pts(A,m,r) for b in pts(B,m,r)
             if parity(a) == parity(b)]
    X = np.array([a+b for a,b in pairs], dtype=np.int64)
    w = np.array([(1+(a != Z))*(1+(b != Z)) for a,b in pairs], dtype=np.int64)
    fx = sum(1+(a != Z) for a,b in pairs if b == Z)
    fy = sum(1+(b != Z) for a,b in pairs if a == Z)
    return X,w,fx,fy

def count(K, grids):
    V = np.array(sorted({(s*a[0],s*a[1],t*b[0],t*b[1])
                         for a,b in K for s,t in SIGNS}), dtype=np.int64)
    # Qhull only proposes simplices. Exclusion needs a verified supporting
    # inequality; inclusion needs verified nonnegative barycentric coordinates.
    U = V[ConvexHull(V).simplices]
    D = np.rint(abs(np.linalg.det(U))).astype(np.int64)
    U,D = U[D != 0],D[D != 0]
    T = np.rint(np.linalg.inv(U)*D[:,None,None]).astype(np.int64)
    assert np.all(U @ T == D[:,None,None]*np.eye(4,dtype=np.int64))
    N = T.sum(axis=2)
    valid = (V @ N.T <= D).all(axis=0)
    H = np.column_stack((N[valid],D[valid]))
    H = np.unique(H // np.gcd.reduce(abs(H),axis=1)[:,None], axis=0)
    out = []
    for m,(X,w,fx,fy) in enumerate(grids,1):
        outer = (X @ H[:,:4].T <= m*H[:,4]).all(axis=1)
        remaining = X[outer]
        for adj,den in zip(T,D):
            Y = remaining @ adj
            inside = (Y >= 0).all(axis=1) & (Y.sum(axis=1) <= m*den)
            remaining = remaining[~inside]
            if not len(remaining):
                break
        assert not len(remaining), ("uncertified point",remaining[0],K)
        out.append((int(w[outer].sum()),fx,fy,1))
    return out

def area2(P):
    return sum(P[i-1][0]*p[1]-P[i-1][1]*p[0] for i,p in enumerate(P))

def search(r):
    polys = catalog(r,2)
    pairs = sorted(combinations_with_replacement(polys,2),
                   key=lambda ab:(sum(map(len,ab)),sum(map(area2,ab)),ab))
    print("rank",r,"fractional polygon representatives",len(polys),
          "unordered polygon pairs",len(pairs),flush=True)
    hist = Counter()
    best = {}
    n = feasible = capped = visited = 0
    for A,B in pairs:
        visited += 1
        grids = None
        for j,K in enumerate(orbits(A,B,r)):
            if j == 24:
                capped += 1
                break
            if grids is None:
                feasible += 1
                grids = [grid(A,B,m,r) for m in (1,2)]
            C1,C2 = count(K,grids)
            trace = (C2[0]-5*C1[0]+10, C2[1]-C1[1]-2, C2[2]-C1[2]-2, 6)
            d,x,y,z = trace
            nums = [d+s*x+t*y+s*t*z for s,t in SIGNS]
            assert all(v % 4 == 0 for v in nums)
            mult = tuple(v//4 for v in nums)
            margin = min(mult)
            n += 1
            hist[margin] += 1
            key = "unequal" if x != y else "equal"
            score = (margin, -abs(x-y), len(K))
            if key not in best or score < best[key][0]:
                best[key] = (score,A,B,K,C1,C2,trace,mult)
            if margin < 0:
                print("DEFICIT",r,A,B,K,C1,C2,trace,mult,flush=True)
                print("edge witnesses",[[edge_witness(P[i-1],p) for i,p in enumerate(P)]
                                        for P in (A,B)],flush=True)
                return
            if n == 1600:
                break
        if n == 1600:
            break
    print("rank",r,"pairs visited/feasible/capped",visited,feasible,capped,
          "hulls tested",n,"min-multiplicity histogram",sorted(hist.items()),flush=True)
    for k,v in best.items():
        print("tight",r,k,"(score,A,B,orbit seeds,chi1,chi2,phi2,multiplicities)",v,flush=True)

for r in (1,2):
    search(r)
```
