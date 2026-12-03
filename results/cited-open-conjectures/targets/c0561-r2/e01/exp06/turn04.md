```python
from itertools import product, combinations
from math import comb, prod
from collections import Counter
from functools import lru_cache
from random import Random
from time import monotonic

# Directly test nonuniform swaps at larger parameters. H is on rank r>d.
# Keep H and exactly those d-sets not contained in any member of H.
# A second, distinct rule first removes individually VC-infeasible orbits
# from H, then recomputes the shadow (it does not just trim the final family).
def batch(m, d, r, seed, trials):
    rng = Random(seed)
    n, k = sum(m), len(m)
    bound = comb(n, d)
    full = list(product(*(range(a+1) for a in m)))
    U = [f for f in full if sum(f)==r]
    L = [f for f in full if sum(f)==d]
    V = U + L
    wu = [prod(comb(a,x) for a,x in zip(m,f)) for f in U]
    wl = [prod(comb(a,x) for a,x in zip(m,f)) for f in L]
    assert sum(wu)==comb(n,r) and sum(wl)==bound
    uall = (1<<len(U))-1
    lall = (1<<len(L))-1
    ubad = sum(1<<i for i,f in enumerate(U)
               if sum(min(x,a-x) for x,a in zip(f,m))>d)
    intervals = {}
    for j,a in enumerate(m):
        eq = [sum(1<<i for i,v in enumerate(V) if v[j]==b) for b in range(a+1)]
        for lo in range(a+1):
            mask = 0
            for hi in range(lo,a+1):
                mask |= eq[hi]
                intervals[j,lo,hi] = mask
    shadows = []
    for f in U:
        b = lall<<len(U)
        for j,x in enumerate(f):
            b &= intervals[j,0,x]
        shadows.append(b>>len(U))

    # Fast exact subset aggregate lookup, with 6 bits per digit.
    def table(vals, union):
        chunks = []
        for off in range(0,len(vals),6):
            z = [0]
            for a in vals[off:off+6]:
                z += [x|a for x in z] if union else [x+a for x in z]
            chunks.append(z)
        def aggregate(b):
            val = i = 0
            if union:
                while b:
                    val |= chunks[i][b&63]
                    b >>= 6
                    i += 1
            else:
                while b:
                    val += chunks[i][b&63]
                    b >>= 6
                    i += 1
            return val
        return aggregate
    shadow, weightU, weightL = table(shadows,True), table(wu,False), table(wl,False)
    probe_order = [s for s in full if sum(s)==d+1]
    # Prefer probes with many witnesses in the globally allowed rank orbits.
    good = (uall^ubad)|(lall<<len(U))
    def containing(s):
        b = uall^ubad
        for j,x in enumerate(s):
            b &= intervals[j,x,m[j]]
        return b
    probe_order.sort(key=lambda s:(-containing(s).bit_count(),prod(x+1 for x in s),s))
    probe_order = [(s,containing(s)) for s in probe_order if containing(s)]
    @lru_cache(None)
    def windows(s):
        out = set()
        for t in product(*(range(x+1) for x in s)):
            b = good
            for j,(a,x,y) in enumerate(zip(m,s,t)):
                b &= intervals[j,y,y+a-x]
            if not b:
                return ()
            out.add(b)
        return tuple(sorted(out,key=int.bit_count))
    def first_shattered(H,lo):
        A = H|(lo<<len(U))
        for s,up in probe_order:
            if H&up:
                boxes = windows(s)
                if boxes and all(A&b for b in boxes):
                    return s
        return None

    # Tests on overlapping block unions; complements and XOR permit
    # incompatible directions. Single-block tests include ordinary boxes.
    groups = [g for z in range(1,k) for g in combinations(range(k),z)]
    cuts = {}
    for g in groups:
        vals = [sum(f[j] for j in g) for f in U]
        for c in range(min(vals)+1,max(vals)+1):
            cuts[g,c] = sum(1<<i for i,x in enumerate(vals) if x>=c)
    keys = sorted(cuts)
    seen = set()
    counts = Counter()
    example = None
    for _ in range(trials):
        a,b = rng.sample(keys,2)
        A,B = cuts[a],cuts[b]
        op = rng.randrange(6)
        H0 = (A&B,A|B,A^B,A&~B,uall^(A|B),uall^(A&B))[op]
        for trim in (False,True):
            H = H0&~ubad if trim else H0
            if not H or H in seen:
                continue
            seen.add(H)
            sh = shadow(H)
            lo = lall^sh
            if not lo:
                counts["uniform"] += 1
                continue
            high, lost = weightU(H),weightL(sh)
            size = bound+high-lost
            counts["mixed"] += 1
            if size<=bound:
                continue
            counts["positive"] += 1
            if H&ubad:
                counts["single orbit rejection"] += 1
                continue
            s = first_shattered(H,lo)
            par = (m,d,r,a,b,op,trim)
            if s is None:
                F = [v for i,v in enumerate(V) if (H|(lo<<len(U)))>>i&1]
                cert = []
                for p in full:
                    if sum(p)!=d+1:
                        continue
                    t = next(t for t in product(*(range(x+1) for x in p))
                             if not any(all(y<=x<=y+u-z for x,y,u,z in zip(f,t,m,p))
                                        for f in F))
                    cert.append((p,t))
                assert not any(v!=w and all(x<=y for x,y in zip(v,w)) for v in F for w in F)
                return counts,example,(par,size,bound,F,cert)
            counts["union rejection"] += 1
            key = (size-bound,len(U)+len(L),par)
            if example is None or key<example[0]:
                example = (key,par,high,lost,size,bound,s,prod(x+1 for x in s),1<<sum(s))
    assert counts["positive"]==counts["single orbit rejection"]+counts["union rejection"]
    return counts,example,None

start = monotonic()
tot = Counter()
best = None
done = []
params = [(5,5,6,6),(8,9,10),(5,6,6,7),(9,10,11),(6,6,7,7),
          (2,5,7,9),(11,11,12),(1,1,13,15),(3,4,8,9),(9,9,9),
          (6,7,7,8),(10,12,13)]
jobs = [(m,d,d+gap) for gap in (1,2,3) for h in (1,3,5) for m in params
        for d in [sum(m)//2-h] if d>=4 and d+gap<=sum(m)//2]
for j,(m,d,r) in enumerate(jobs):
    if monotonic()-start>235:
        break
    c,e,hit = batch(m,d,r,92000+j,540)
    tot.update(c)
    done.append((sum(m),d,r))
    if e and (best is None or e[0]<best[0]):
        best=e
    if hit:
        print("COUNTEREXAMPLE (parameters, size, bound, retained vectors, certificate)",hit,flush=True)
        break
    if (j+1)%20==0:
        print("jobs",j+1,dict(tot),flush=True)
print("completed",len(done),"of",len(jobs),"distinct n",sorted({n for n,d,r in done}))
print("counts (distinct per capacity/d/r, uniform cases excluded from mixed):",dict(tot))
print("closest rejected positive mixed example: (key, (m,d,r,cutA,cutB,op,trim),"
      " upper weight, lost lower weight, size, bound, shattered s, count patterns, concrete traces)",best)
print("operations indexed 0..5: intersection, union, XOR, A minus B, neither, not both;"
      " cut (g,c) means sum of counts on zero-indexed blocks g >= c")
```
