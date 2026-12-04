```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"

import tempfile
from pathlib import Path
root = Path(tempfile.mkdtemp(prefix="harborth18_h8_", dir=".")).resolve()
print("Workspace:", str(root), flush=True)

src = r'''
from pathlib import Path
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
try:
    from threadpoolctl import threadpool_limits
    _blas_limit = threadpool_limits(limits=1, user_api="blas")
except ImportError:
    pass

root = Path(__file__).resolve().parent
units = (1,5,7,11,13,17)
aff = [(a,b) for a in units for b in range(18)]
def supports():
    seen, reps = set(), []
    for h in combinations(range(18), 8):
        if h in seen:
            continue
        reps.append(h)
        seen.update(tuple(sorted((a*y+b)%18 for y in h)) for a,b in aff)
    assert len(seen) == comb(18,8)
    return reps
reps = supports()

def stabilizer(h):
    return [tuple(h.index(z) for z in image)
            for a,b in aff
            for image in [tuple((a*y+b)%18 for y in h)]
            if set(image)==set(h)]

def fixed(p, cap):
    unseen = set(range(8))
    f = [1]+[0]*37
    while unseen:
        j = next(iter(unseen))
        d = 0
        while j in unseen:
            unseen.remove(j)
            d += 1
            j = p[j]
        f = [sum(f[i-d*v] for v in range(1,cap+1) if i>=d*v) for i in range(38)]
    return f[37]

def orbitcounts(perms):
    c = [0]
    for cap in (5,6,7):
        a = sum(fixed(p,cap) for p in perms)
        assert a%len(perms)==0
        c.append(a//len(perms))
    return np.diff(c)

def w(s):
    return 108*(s%18==0)-36*(s%9==0)-24*(s%6==0)+8*(s%3==0)-3*(s%2==0)+1
W = np.array([[w(s+t) for t in range(18)] for s in range(18)], dtype=np.float64)
wv = np.array([w(s) for s in range(18)], dtype=np.int64)
sizes = (np.indices((7,)*4).reshape(4,-1).T+1).astype(np.uint8)
groups = {i: np.flatnonzero(sizes.sum(axis=1)==i) for i in range(4,29)}
place = np.array([1<<(3*i) for i in range(8)], dtype=np.int32)
T = comb(37,18)
assert T*max(abs(w(s)) for s in range(18)) < 2**53

def half(h):
    # For every assignment of four row sizes, count distinct-point subsets by (length,sum).
    d = np.zeros((1,19,18), dtype=np.float64)
    d[0,0,0] = 1
    for y in h:
        nxt = np.empty((len(d),7,19,18), dtype=np.float64)
        for m in range(7):
            d[:,1:] += np.roll(d[:,:-1],y,axis=2)
            nxt[:,m] = d
        d = nxt.reshape(-1,19,18)
    return d

def direct(h,c):
    d = np.zeros((19,18), dtype=np.int64)
    d[0,0] = 1
    for y,m in zip(h,c):
        for _ in range(int(m)):
            d[1:] += np.roll(d[:-1],y,axis=1)
    assert d[18].sum()==T
    return int(d[18] @ wv)

def scan_one(i):
    h = reps[i]
    perms = stabilizer(h)
    total = orbitcounts(perms)
    L, R = half(h[:4]) @ W, half(h[4:])
    cc, ss = [], []
    raw = 0
    for l in range(9,29):
        r = 37-l
        il, ir = groups[l], groups[r]
        j0, j1 = max(0,18-r), min(18,l)
        A = L[il,j0:j1+1].reshape(len(il),-1)
        B = np.ascontiguousarray(R[ir,18-j1:19-j0][:,::-1]).reshape(len(ir),-1)
        # Each signed dot product has absolute-term sum <= max|w| * binom(37,18),
        # so all operations here are exact integers even in binary64.
        scores = A @ B.T
        raw += scores.size
        if l==18:
            assert scores[0,-1]==direct(h, np.r_[sizes[il[0]],sizes[ir[-1]]])
        a,b = np.nonzero(scores<=0)
        if not len(a):
            continue
        c = np.column_stack((sizes[il[a]], sizes[ir[b]]))
        v = scores[a,b].astype(np.int64)
        base = c @ place
        keep = np.ones(len(c),dtype=bool)
        for p in perms:
            if p!=tuple(range(8)):
                keep &= base <= c[:,p] @ place
        cc.append(c[keep])
        ss.append(v[keep])
    c = np.vstack(cc) if cc else np.empty((0,8),dtype=np.uint8)
    s = np.concatenate(ss) if ss else np.empty(0,dtype=np.int64)
    if len(c):
        assert direct(h,c[s.argmin()]) == s.min()
    cap = np.max(c,axis=1) if len(c) else np.empty(0,dtype=np.uint8)
    hist = np.array([[total[z-5],np.sum((cap==z)&(s<0)),np.sum((cap==z)&(s==0))]
                     for z in (5,6,7)],dtype=np.int64)
    if len(perms)==1:
        assert raw==sum(total)
    np.savez(root/f"s{i:04}.npz", h=h, c=c, s=s, hist=hist)
    return hist

def scan(seconds=230):
    start = monotonic()
    summed = np.zeros((3,3),dtype=np.int64)
    done = 0
    for i in range(len(reps)):
        fn = root/f"s{i:04}.npz"
        if fn.exists():
            with np.load(fn) as z:
                summed += z["hist"]
        else:
            if monotonic()-start >= seconds:
                break
            summed += scan_one(i)
        done += 1
    print("Height supports up to affine equivalence:",len(reps))
    print("Completed supports:",done,"of",len(reps))
    print("Rows: exact maximum 5,6,7. Columns: profile orbits, S<0, S=0.")
    print(summed, flush=True)
'''
module = root / "height_scan.py"
module.write_text(src)
ns = {"__file__": str(module)}
exec(compile(src, str(module), "exec"), ns)
ns["scan"]()
```
