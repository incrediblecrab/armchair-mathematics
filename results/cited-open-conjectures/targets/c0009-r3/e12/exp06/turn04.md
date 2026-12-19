```python
from itertools import permutations, islice, combinations, product
from math import comb, factorial
from collections import Counter
import numpy as np

# Order-free census of ALL heterogeneous two-run splits at (54,3).
# Choosing floor(w/g) disjoint consecutive g-blocks in each run gives
# a smaller ordered quotient. A k-path there lifts to a g*k path:
# traverse each mirrored pair of blocks back and forth g times, then
# use its original bridge to the next pair; a central block is a clique.
a, t, v = 54, 12, 11
blue = np.array([[4 <= abs(i-j) <= 7 for j in range(v)] for i in range(v)], dtype=int)
maskbits = ((np.arange(1<<v)[:,None] >> np.arange(v)) & 1).astype(int)

def best_batch(w):
    n, m = w.shape
    L = np.ones_like(w, dtype=np.uint8)
    R = np.ones_like(L)
    for d in range(1,n):
        diff = np.abs(w[:-d] - w[d:])
        ok = (diff <= 3) | (diff >= 8)
        f = (1 + R[d:])*ok
        r = (1 + L[:-d])*ok
        np.maximum(L[:-d], f, out=L[:-d])
        np.maximum(R[d:], r, out=R[d:])
    return np.maximum(L.max(axis=0), R.max(axis=0))

def dihedral(mask):
    return {sum(1<<((h+e*i)%11) for i in range(11) if mask>>i&1)
            for h in range(11) for e in (-1,1)}

# For large g only the heavier run at each site can supply a block.
# Compute exact min over every ordering of EACH induced subset, not
# just its peeling lower bound. Restrict first two entries to orbit
# representatives under the set stabilizer; vectorize all completions.
exactmin = np.zeros(2048,dtype=np.int8)
seen = {0}
orbitstats = Counter()
for mask in range(1,2048):
    if mask in seen: continue
    orbit = dihedral(mask)
    seen.update(orbit)
    sites = tuple(i for i in range(11) if mask>>i&1)
    k = len(sites)
    if k <= 1:
        low = k
    else:
        stab = [tuple((h+e*i)%11 for i in range(11)) for h in range(11) for e in (-1,1)
                if {(h+e*i)%11 for i in sites} == set(sites)]
        low = k
        tested = 0
        for x,y in permutations(sites,2):
            if (x,y) != min((s[x],s[y]) for s in stab): continue
            it = permutations(z for z in sites if z not in (x,y))
            while chunk := list(islice(it,8192)):
                w = np.empty((k,len(chunk)),dtype=np.int8)
                w[0],w[1] = x,y
                if k>2: w[2:] = np.array(chunk,dtype=np.int8).T
                low = min(low,int(best_batch(w).min()))
                tested += len(chunk)
        orbitstats[k] += tested
    exactmin[list(orbit)] = low
assert exactmin[-1] == 6 and len(seen)==2048
print("exact transversal minima by (number of sites, minimum red maximum):",
      sorted(Counter((int(x.sum()),int(y)) for x,y in zip(maskbits,exactmin)).items()))
print("ordered transversal evaluations:",dict(sorted(orbitstats.items())),flush=True)

# For each g the block count at a site takes at most two consecutive
# values. Include every induced subset peel test: the best excess
# choose(n'-k+2,2)-m_blue is attained on the full block set whenever
# positive and n'-k+1 >= the maximum blue degree. Otherwise directly
# enumerate all induced site subsets rather than relying on monotonicity.
def capacity_tables(g):
    k = (a+g-1)//g
    vals = np.array([s//g+(t-s)//g for s in range(1,7)])
    small = int(vals.min())
    assert vals.max() <= small+1
    flags = (vals-small).astype(int)
    q = small + maskbits
    qn = q.sum(axis=1)
    edges = ((q@blue)*q).sum(axis=1)//2
    ex = (qn-k+2)*(qn-k+1)//2 - edges
    full = (qn>=k)&(ex>0)
    reject = full.copy()
    # Mask with 0/1 block counts additionally has the exact permutation result.
    if small==0:
        reject |= exactmin>=k
    # In a partial selection, block counts attaining any strict excess
    # may be taken at endpoints {0,q_i}: the peel excess numerator is
    # convex in each coordinate on sum>=k, and is nonpositive at sum=k-1
    # when a blue edge exists (zero otherwise). A clique is checked too.
    # Enumerating endpoints gives valid certificates even without this observation.
    for h in np.flatnonzero(~reject):
        sub = maskbits*q[h]
        n = sub.sum(axis=1)
        m = ((sub@blue)*sub).sum(axis=1)//2
        if np.any((n>=k)&((n-k+2)*(n-k+1)//2 > m)):
            reject[h] = True
    return flags,full,reject

# Enumerate 6^11 assignments exactly via bitsets of 6^6 suffix choices.
pre = np.array(list(product(range(6),repeat=5)),dtype=np.int8)
suf = np.array(list(product(range(6),repeat=6)),dtype=np.int8)
univ = (1<<len(suf))-1
alive0 = [univ]*len(pre)
alive1 = alive0.copy()
tables = {}
for g in range(2,13):
    flags,full,reject = capacity_tables(g)
    pm = flags[pre] @ (1<<np.arange(5))
    sm = flags[suf] @ (1<<np.arange(5,11))
    def suffixbits(arr, p):
        return int.from_bytes(np.packbits(~arr[sm+p],bitorder='little').tobytes(),'little')
    simple = [suffixbits(full,p) for p in range(32)]
    strong = [suffixbits(reject,p) for p in range(32)]
    for j,p in enumerate(pm):
        alive0[j] &= simple[p]
        alive1[j] &= strong[p]
    tables[g] = (flags,reject)
    print("g",g,"remaining of",6**11,"full-peel only",sum(x.bit_count() for x in alive0),
          "including subset certificates",sum(x.bit_count() for x in alive1),flush=True)

surv = sum(x.bit_count() for x in alive1)
print("partition of labeled split types:",6**11-surv,"excluded,",surv,"not excluded")
for s in range(6):
    mask = 2047
    print("uniform", (s+1,11-s), "rejected by g",
          [g for g,(f,r) in tables.items() if r[mask*int(f[s])]])
# Audit the packing and conclusions on explicit assignments.
rng = np.random.default_rng(4705404)
for _ in range(200):
    i,j = int(rng.integers(len(pre))),int(rng.integers(len(suf)))
    z = np.r_[pre[i],suf[j]]
    ok = not any(bool(r[int(f[z] @ (1<<np.arange(11)))]) for f,r in tables.values())
    assert ok == bool((alive1[i]>>j)&1)
incumbent = np.array([6,3,6,1,5,1,5,3,1,2,2])-1
print("60-vertex-path incumbent split types, surviving blocks test:",
      (incumbent+1).tolist(),not any(r[int(f[incumbent]@(1<<np.arange(11)))]
                                    for f,r in tables.values()),flush=True)
```
