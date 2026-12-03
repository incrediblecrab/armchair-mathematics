```python
import math, time
from functools import reduce
from itertools import product
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack

def search(name, n, d, key, seconds):
    N = 1 << n
    xs = np.arange(N, dtype=np.int64)
    pc = np.array([x.bit_count() for x in range(N)])
    wt = n - 2*pc
    keys = [key(x) for x in range(N)]
    representatives = sorted(set(k for k,w in zip(keys,wt) if w > 0))
    idx = {k:i for i,k in enumerate(representatives)}
    m = len(idx)
    ori = np.where(wt > 0, 1, -1)
    ix = np.array([idx[keys[x if wt[x] > 0 else N-1-x]] for x in range(N)])
    w = np.bincount(ix, weights=abs(wt), minlength=m).astype(np.int64)
    seen, rows = set(), []
    for s,k in enumerate(keys):
        if pc[s] <= d or not pc[s]%2 or k in seen:
            continue
        seen.add(k)
        char = 1 - 2*(pc[xs & s] % 2)
        a = np.bincount(ix, weights=ori*char, minlength=m).astype(np.int64)
        g = reduce(math.gcd, map(int,a), 0)
        if g:
            rows.append(a//g)
    A = np.array(rows, dtype=np.int64).reshape(-1,m)
    r = len(A)
    target = math.isqrt(d*N*N)+1
    print(name, "signs",m,"forbidden rows",r,"target",target,flush=True)

    # Slack makes the LP feasible at every node. Its dual is ONLY a hint:
    # prune solely using an integer Lagrangian upper bound for A t = 0.
    H = hstack([csr_matrix(A), eye(r), -eye(r)],format="csr")
    M, Q = 262144, 65536
    c = np.r_[-w, np.full(2*r,M)]
    bounds = np.array([(-1.,1.)]*m + [(0.,np.inf)]*(2*r))
    zeros = np.zeros(r)
    assert Q*(int(w.sum()) + (M+1)*int(abs(A).sum())) < 2**62
    nodes = leaves = 0
    start = time.monotonic()

    def visit():
        nonlocal nodes, leaves
        if time.monotonic()-start > seconds:
            raise TimeoutError
        nodes += 1
        sol = linprog(c, A_eq=H, b_eq=zeros, bounds=bounds, method="highs-ds")
        if not sol.success:
            raise RuntimeError(sol.message)
        y = np.rint(Q*np.clip(sol.eqlin.marginals,-M,M)).astype(np.int64)
        v = Q*w + y@A
        lo, hi = bounds[:m,0].astype(np.int64), bounds[:m,1].astype(np.int64)
        upper = int(np.maximum(v*lo,v*hi).sum())
        if nodes == 1:
            print("root certified singletonSum upper", Fraction(upper,Q*N),flush=True)
        if upper < Q*target:
            leaves += 1
            return None
        x = sol.x[:m]
        t = np.where(x >= 0,1,-1)
        if int(w@t) >= target and np.all(A@t == 0):
            return t
        free = np.flatnonzero(lo != hi)
        if not len(free):
            leaves += 1
            return None
        j = free[np.argmax((1-np.minimum(1,abs(x[free])))*(0.2+w[free]/w.max()))]
        for b in (t[j],-t[j]):
            bounds[j] = (b,b)
            result = visit()
            if result is not None:
                return result
        bounds[j] = (-1,1)
        return None

    try:
        hit = visit()
    except TimeoutError:
        print("unresolved after",nodes,"LP nodes;",leaves,"closed leaves",flush=True)
        return False
    if hit is None:
        print("EXACT EXCLUSION:",nodes,"nodes,",leaves,"closed leaves",flush=True)
        return False
    f = ori*hit[ix]
    F = f.copy()
    for j in range(n):
        L = 1<<j
        z = F.reshape(-1,2*L)
        a,b = z[:,:L].copy(),z[:,L:].copy()
        z[:,:L],z[:,L:] = a+b,a-b
    degree = int(pc[F != 0].max())
    T = sum(int(F[1<<i]) for i in range(n))
    assert F[0] == 0 and degree <= d and T > 0 and T*T > degree*N*N
    print("HIT: degree",degree,"T",T,"N",N,
          "negative keys on positive-weight half",
          [k for k,t in zip(representatives,hit) if t < 0],flush=True)
    return True

def distinguished(x):
    a = [(x>>(3*j)&7).bit_count() for j in range(5)]
    return (a[0],*sorted(a[1:]))

rot = [min(((a<<j)|(a>>(4-j)))&15 for j in range(4)) for a in range(16)]
def fours(x):
    return (x>>12,*(rot[x>>(4*j)&15] for j in range(3)))
def triples(x):
    return (x>>12,*((x>>(3*j)&7).bit_count() for j in range(4)))

for args in [("distinguished triple",15,7,distinguished,62),
             ("rotated four-blocks",13,5,fours,90),
             ("symmetric triples",13,5,triples,90)]:
    if search(*args):
        break
```
