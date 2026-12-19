```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from scipy.optimize import linprog
import sympy as sp

# Split on just one 17-cycle of internal-edge comparisons at a time.
# Dihedral symmetry reduces its 131072 orientations to about 4000.
# Check every pruning conflict in exact arithmetic and propagate its orbit.
n = 17
full = (1 << n) - 1
eye = np.eye(n, dtype=np.int64)
def rot(x, k):
    return ((x << k) & full) | (x >> (n-k))
@lru_cache(None)
def orientations(x):
    y = full ^ int(format(x, "017b")[::-1], 2)
    return tuple(sorted({rot(z,k) for k in range(n) for z in (x,y)}))

seen = set()
reps = []
for m in range(1 << n):
    if m not in seen:
        orbit = orientations(m)
        seen.update(orbit)
        reps.append(m)
print("dihedral orientation representatives", len(reps), flush=True)

def setup(step):
    ls = (4,4,3,3,3) if step == 4 else (4,3,4,3,3)
    c, a = [], []
    for s in range(n):
        b = np.roll(np.repeat(range(5), ls), s)
        cc = [eye[i]+eye[j] for i,j in combinations(range(n),2)
              if min(j-i,n-j+i) <= 2 and b[i] != b[j]]
        c.append(cc)
        a.append([eye[(s+t)%n]+eye[(s+t+3)%n] for t in (0,step)])
    return np.array(c), np.array(a)

def exact_conflict(A, rhs):
    F = linprog(np.ones(len(rhs)), A_eq=np.vstack((A.T,rhs)),
                b_eq=[0]*A.shape[1]+[-1], bounds=(0,None),method="highs")
    if not F.success:
        raise RuntimeError(F.message)
    ids = np.flatnonzero(F.x > 1e-10)
    # First try a common integer scaling, then exact elimination.
    from fractions import Fraction
    from math import lcm
    for limit in (100,10000,10000000):
        f = [Fraction(float(t)).limit_denominator(limit) for t in F.x[ids]]
        den = lcm(*(x.denominator for x in f))
        if den.bit_length() > 45:
            continue
        z = np.array([int(t*den) for t in f], dtype=object)
        if all(z @ A[ids] == 0) and z @ rhs[ids] < 0:
            return ids[z != 0]
    H = sp.Matrix(np.vstack((A[ids].T,rhs[ids])).tolist())
    y, par = H.gauss_jordan_solve(sp.Matrix([0]*A.shape[1]+[-1]))
    y = y.xreplace({p:0 for p in par})
    assert min(y) >= 0
    return ids[[bool(t) for t in y]]

def search(step, seconds):
    c,a = setup(step)
    # Coordinates are ordinary residue starts. Reflection permutes the
    # starts by s -> const-s and swaps the two long blocks; the arbitrary
    # additive constant is covered by rotations.
    cuts = {(p,b):{tuple(c[p].sum(axis=0)-15*a[p,b])}
            for p in range(n) for b in (0,1)}
    covered = np.zeros(1 << n,dtype=bool)
    masks = np.arange(1 << n,dtype=np.int64)
    hist = Counter()
    escaped = []
    calls = 0
    start = time.monotonic()
    order = sorted(reps,key=lambda m:(abs(2*m.bit_count()-n),m))
    for ix,m in enumerate(order):
        if time.monotonic()-start > seconds:
            print("time cutoff at representative",ix,flush=True)
            break
        if covered[m]:
            continue
        bits = [(m>>p)&1 for p in range(n)]
        while True:
            rows, rhs, src = [], [], []
            for p,b in enumerate(bits):
                rows.append(a[p,1-b]-a[p,b]); rhs.append(0); src.append(p)
                for row in cuts[p,b]:
                    rows.append(row); rhs.append(-1); src.append(p)
            A = np.array(rows,dtype=np.int64)[:,:-1]
            rhs = np.array(rhs,dtype=np.int64)
            # All rows annihilate the all-ones vector, so fix h[16]=0.
            L = linprog(np.zeros(n-1), A_ub=A, b_ub=rhs, bounds=(None,None),
                        method="highs")
            calls += 1
            if L.status == 2:
                ids = exact_conflict(A,rhs)
                positions = {src[i] for i in ids}
                U = sum(1<<p for p in positions)
                V = m&U
                hist[len(positions)] += 1
                rev = lambda t:int(format(t,"017b")[::-1],2)
                for u,v in ((U,V),(rev(U),rev(U^V))):
                    for k in range(n):
                        uk,vk = rot(u,k),rot(v,k)
                        covered |= ((masks & uk) == vk)
                break
            if not L.success:
                raise RuntimeError(L.message)
            h = np.r_[L.x,0.]
            top = np.argsort(c@h,axis=1)[:,-9:]
            added = 0
            for p,b in enumerate(bits):
                row = c[p,top[p]].sum(axis=0)-9*a[p,b]
                if row@h > -0.99999 and tuple(row) not in cuts[p,b]:
                    cuts[p,b].add(tuple(row)); added += 1
            if not added:
                for scale in (10,1000,1000000):
                    hi = np.rint(scale*h).astype(np.int64)
                    gaps = np.sort(c@hi,axis=1)[:,-9:].sum(axis=1)-9*(a@hi).max(axis=1)
                    if gaps.max()<0:
                        break
                else:
                    raise RuntimeError("unverified top-nine escape")
                escaped.append(m)
                if len(escaped) <= 2:
                    print("single-type top-nine escape",step,m,hi.tolist(),
                          "max gap",int(gaps.max()),flush=True)
                break
        if covered.all():
            break
    print("step",step,"exactly ruled out",int(covered.sum()),"of",1<<n,
          "LP calls",calls,"conflict sizes",dict(hist),
          "escapes seen",len(escaped),"uncovered dihedral reps",
          sum(not covered[m] for m in reps),flush=True)
    return covered,escaped

for step in (4,7):
    covered,esc = search(step,105)
    if covered.all():
        print("UNIVERSAL: this placement type alone certifies max(3C-13I)>=0",
              "by the nine-term AM-GM bound and continuity.",flush=True)
        break
```
