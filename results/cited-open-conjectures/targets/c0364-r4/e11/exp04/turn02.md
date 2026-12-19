```python
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
import random, sys, time
import numpy as np

work = Path("lrmatch-za7ab32_").resolve()
sys.path.insert(0, str(work))
from lr import pts, hive, fibers, repeats, diffs, conjugate

rows = np.memmap(work/"records.bin", mode="r", dtype=np.uint8).reshape(-1,88)
groups = defaultdict(list)
for start in range(0,len(rows),8192):
    ds = diffs(rows[start:start+8192])
    assert np.all((ds==0)|(ds==1)) and np.all(ds.max(axis=1)==1)
    for i,d in enumerate(ds,start):
        groups[d.tobytes()].append(i)
interior = [t for t,(i,j) in enumerate(pts(8)) if 0<i<j<8]

@lru_cache(None)
def lift_indices(m):
    # The m nearest coarse vertices, with triangular barycentric multiplicities.
    idx = {p:i for i,p in enumerate(pts(8))}
    out = []
    for I,J in pts(8*m):
        i,s = divmod(I,m)
        j,t = divmod(J,m)
        mid = (i,j+1) if s<=t else (i+1,j)
        vs = [(i,j)]*(m-max(s,t)) + [mid]*abs(s-t) + [(i+1,j+1)]*min(s,t)
        out.append([idx[v] for v in vs])
    return np.array(out,np.intp)

def lift(v,m):
    return v[lift_indices(m)].sum(axis=1,dtype=np.int32)

def offsets(sig,m):
    U = np.zeros(len(pts(8)),np.int32)
    U[interior] = np.frombuffer(sig,np.int8)
    T = lift(U,m)
    assert set(T.tolist()) == set(range(m+1))
    return np.minimum(T[None,:],np.arange(m+1,dtype=np.int32)[:,None])

# Exhaust all displacement classes; every pair in a class uses the same offsets
# if the formula below holds. Compute cardinalities from actual integer vectors.
pair_hist = Counter()
class_hist = Counter()
matched = {s:g for s,g in groups.items() if len(g)>=2}
for s,g in matched.items():
    sizes = []
    for m in (2,3):
        F = offsets(s,m)
        sizes.append(len({(v+w).tobytes() for v in F for w in F}))
    class_hist[tuple(sizes)] += 1
    pair_hist[tuple(sizes)] += len(g)*(len(g)-1)//2
print("records, all classes, matched classes:",len(rows),len(groups),len(matched))
print("class histogram; pair-weighted histogram before base filtering:",class_hist,pair_hist,flush=True)

# Compare the proposed entire fiber, not just its cardinality, with the original
# exact max-convolution enumeration and independent LR validity checks.
rng = random.Random(20261204)
sample = rng.sample(list(matched),min(512,len(matched)))
checks = Counter()
for s in sample:
    for i in rng.sample(matched[s],2):
        rec = rows[i].tobytes()
        a,b = sorted((hive(np.array(list(rec[:8])),rec[k:k+32],4) for k in (24,56)),key=tuple)
        assert np.array_equal((b-a)[interior],np.frombuffer(s,np.int8))
        for m in (2,3):
            F = lift(a,m) + offsets(s,m)
            actual = repeats(rec,m)
            assert all(np.array_equal(v,w) for v,w in zip(F,actual))
            checks[m] += 1
print("full repeated fibers cross-checked against convolution and LR inequalities:",checks,flush=True)

# Count base tableaux explicitly for a reproducible shard of distinct conjugate
# targets. Restrict on B's rank; do not use x+y's linear-law exclusion on B.
seen = set()
out = Counter()
rankhist = Counter()
rep = None
t0 = time.monotonic()
for trial in range(30000):
    s = rng.choice(sample)
    i,j = rng.sample(matched[s],2)
    x,y = rows[i].tobytes(),rows[j].tobytes()
    z = tuple(tuple(a+b for a,b in zip(x[k:k+8],y[k:k+8])) for k in (0,8,16))
    B = tuple(map(conjugate,z))
    if len(B[2])<=8 or B in seen:
        continue
    seen.add(B)
    base = fibers(z[0],z[2],8,mu=z[1],cap=4).get(0,[])
    out[min(4,len(base))] += 1
    if len(base)==3:
        rankhist[len(B[2])] += 1
        if rep is None:
            rep = (i,j,B)
    if sum(rankhist.values())==2000 or time.monotonic()-t0>90:
        break
print("distinct B tested, exhaustive base =3 or capped >=4:",len(seen),dict(out),
      "base-three by conjugate rank:",dict(sorted(rankhist.items())),"first representative:",rep)
```
