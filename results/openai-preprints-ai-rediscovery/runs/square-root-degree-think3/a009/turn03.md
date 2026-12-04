```python
from math import comb, isqrt
from collections import Counter
import numpy as np
from sympy import Matrix
from scipy.optimize import linprog

# At n=16 test each shell profile against the simultaneous incidences of
# *all* its shells at a vertex. Counts below always count output +1.
n = 16
levels = [1, 3, 5, 7]

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def H(n, l, j):
    return sum((-1)**t * C(j, t) * C(n-j, l-t) for t in range(l+1))

def inverse_numer(rows):
    u = Matrix(rows).inv()
    from sympy import ilcm
    m = int(ilcm(*(x.q for x in u)))
    return np.array(u*m, dtype=np.int64), m

shell = np.array([[H(n,l,j) for j in levels] for l in range(n+1)])
edge = np.array([[H(n-1,l,j-1) for j in levels] for l in range(n)])
volume = np.array([C(n,l) for l in range(n+1)])
inc_vol = np.array([C(n-1,l-1) for l in range(n+1)])
g_inv, g_den = inverse_numer([[1,0,0,0], *shell[:3].tolist()])
v_inv, v_den = inverse_numer([[1,0,0,0], *edge[:3].tolist()])

def profiles(K):
    for N0 in (0,1):
        for N1 in range(17):
            for N2 in range(121):
                u = g_inv @ [K, 64*(2*N0-1), 64*(2*N1-16), 64*(2*N2-120)]
                if np.any(u % g_den):
                    continue
                g = u // g_den
                w = shell @ g + 64*volume
                if np.any(w % 128):
                    continue
                N = w // 128
                if np.all((0 <= N) & (N <= volume)):
                    yield g, N

def vertex_rows(g, N):
    K = int(g[0])
    # Both orientations of every pair fold have 15-input score <=168/64.
    # T_ij is the scaled sum of triples containing the pair; it is even.
    h = 2*((K-168+1)//2)
    lo = h
    hi = min(64, K-15*h)
    if lo > hi:
        return None
    def candidates(l):
        lo = max(0, N[l] - (volume[l]-inc_vol[l]))
        hi = min(inc_vol[l], N[l])
        return np.arange(lo, hi+1)
    a, p1, p2, p3 = np.array(np.meshgrid(np.arange(lo,hi+1),
        candidates(1), candidates(2), candidates(3), indexing="ij")).reshape(4,-1)
    rhs = np.stack([a,64*(N[0]-p1),64*(N[1]-p1-p2),64*(N[2]-p2-p3)])
    v = v_inv @ rhs
    ok = np.all(v % v_den == 0, axis=0)
    v = (v[:,ok] // v_den).T
    if not len(v):
        return None
    a, B = v[:,0], v[:,1]
    ok = ((2*B <= -15*h) & (15*(h-2*a) <= 2*B)
          & (15*h-2*(K-a) <= 2*B)
          & (15*a*a+(K-a)**2 <= 15*4096))
    v = v[ok]
    # The upper and lower capacities test BOTH restrictions at this bit.
    p = np.zeros((len(v),1), dtype=np.int64)
    for l in range(8):
        d = v @ edge[l]
        w = 64*(N[l]-p[:,-1]) - d
        q = w//64
        ok = ((w % 64 == 0) & (0 <= q) & (q <= inc_vol[l+1])
              & (q <= N[l+1]) & (N[l+1]-q <= volume[l+1]-inc_vol[l+1]))
        v = v[ok]
        p = np.column_stack([p[ok], q[ok]])
        if not len(v):
            return None
    return v, p

def mark_bounds(l, count, marked):
    # Extreme total marked incidence of `count` distinct l-sets.
    def take(js):
        left = count
        s = 0
        for j in js:
            use = min(left, C(marked,j)*C(n-marked,l-j))
            s += j*use
            left -= use
        assert left == 0
        return s
    return take(range(l+1)), take(range(l,-1,-1))

stage = Counter()
survive = []
target = None
for K in range(170,180):
    for g,N in profiles(K):
        stage[K,"global"] += 1
        data = vertex_rows(g,N)
        if data is None:
            continue
        v,p = data
        stage[K,"local"] += 1
        # A type is a single *joint* vertex row, not a separately chosen
        # vertex incidence for each level. Couple rows by incidence totals.
        eq = np.vstack([np.ones(len(v)), v.T, p[:,1:4].T])
        rhs = [16, *(g*np.array(levels)), *(np.arange(1,4)*N[1:4])]
        ub, bound = [], []
        for l in range(2,9):
            low,high = mark_bounds(l, int(N[l]), int(N[1]))
            vec = p[:,1]*p[:,l]
            ub.extend([vec,-vec])
            bound.extend([high,-low])
        lp = linprog(np.zeros(len(v)), A_eq=eq, b_eq=rhs, A_ub=ub, b_ub=bound,
                     bounds=(0,16), method="highs")
        if lp.status == 2:
            continue
        if not lp.success:
            raise RuntimeError(lp.message)
        stage[K,"coupled"] += 1
        survive.append((K,tuple(map(int,g)),tuple(map(int,N[:3])),len(v)))
        if tuple(g) == (170,-398,510,-346):
            target = [(tuple(map(int,v[i])),tuple(map(int,p[i])),round(float(x),5))
                       for i,x in enumerate(lp.x) if x>1e-8]

print("K : global, nonempty vertex domain, coupled LP feasible")
for K in range(170,180):
    print(K, *(stage[K,s] for s in ("global","local","coupled")))
print("First surviving profiles:",survive[:12])
print("Known 85/32 profile, fractional solution (None if eliminated):",target)
```
