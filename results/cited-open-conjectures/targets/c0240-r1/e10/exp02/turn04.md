```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Keep the same half-threshold construction, but remove the run-profile
# restriction at the starting modulus. The only possible winning D have
# an overlap >=8: otherwise the pair-incidence bound below excludes them.
n = 25
U = (1 << n) - 1
Ks = (4, 6, 8)
def pts(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def rot(m, s):
    s %= n
    return ((m << s) & U) | (m >> (n-s))
def mask(xs):
    return sum(1 << x for x in xs)
def norm(m):
    return m >> ((m & -m).bit_length()-1)

weak = {k: 1 + comb(k,2)*127//comb(k//2,2) for k in Ks}
print("eligible caps when all distinct-shift overlaps <=7:", weak, flush=True)

# Every nonzero shift is equivalent to 1 or 5 by multiplication by a unit.
Ds, seen = [], set()
for tail in combinations(range(1,25),9):
    d = 1 | mask(tail)
    if max((d & rot(d,1)).bit_count(), (d & rot(d,5)).bit_count()) < 8 or d in seen:
        continue
    Ds.append(d)
    for u in range(1,25):
        if u%5:
            z = mask((u*x)%25 for x in pts(d))
            seen.update(rot(z,h) for h in range(25))
period = {d: next(j for j in (1,5,25) if rot(d,j)==d) for d in Ds}
print("all overlap >=8 affine classes by least period:",
      dict(Counter(period.values())), flush=True)

# Counts of intersections: a translate of J is contained in -D once
# for each point common to the hosts D+h, h in J.
R, idx, stabilizers, delete = {}, {}, {}, {}
for j in range(2,9):
    reps, ids, stab = [], {}, []
    for tail in combinations(range(1,n),j-1):
        m = 1 | mask(tail)
        if m not in ids:
            i = len(reps)
            reps.append(m)
            tr = {rot(m,-x) for x in pts(m)}
            ids.update((a,i) for a in tr)
            stab.append(j//len(tr))
    R[j], idx[j], stabilizers[j] = reps, ids, np.array(stab,np.int32)
    assert sum(25//s for s in stab)==comb(25,j)
    if j>2:
        cols = np.fromiter((idx[j-1][norm(m^(1<<x))] for m in reps for x in pts(m)),
                           dtype=np.int32, count=j*len(reps))
        rows = np.repeat(np.arange(len(reps),dtype=np.int32),j)
        delete[j] = csr_matrix((np.ones(len(cols),np.int32),(rows,cols)),
                               shape=(len(reps),len(R[j-1])))

def eligible_arrays(d):
    neg = tuple((-x)%25 for x in pts(d))
    power = {}
    for j in range(2,9):
        ids = [idx[j][norm(mask(t))] for t in combinations(neg,j)]
        counts = np.bincount(ids,minlength=len(R[j])).astype(np.int32)*stabilizers[j]
        power[j] = (1 << counts)-1
    for k in Ks:
        r = k//2
        scale = factorial(k-r)
        v = power[r].copy()
        for j in range(r+1,k+1):
            c = (-1)**(j-r)*comb(j-1,r-1)*(scale//factorial(k-j))
            v = delete[j] @ v + c*power[j]
        assert np.all(v%scale==0)
        E = 1+v//scale
        assert E.min()>=1 and E.max()<=2048
        yield k,E

@lru_cache(maxsize=1)
def weights(d):
    wh = {}
    for h in range(25):
        z = x = rot(d,h)
        while True:
            wh[x] = wh.get(x,0) | (1 << h)
            if not x:
                break
            x = (x-1)&z
    w = Counter(wh.values())
    assert sum(m.bit_count()*v for m,v in w.items())==25*1024
    return w

def solve(d,h,cert=False):
    k = h.bit_count()
    groups = defaultdict(list)
    strict = []
    for m,w in weights(d).items():
        t = m&h
        j = t.bit_count()
        if 2*j==k:
            groups[t].append((m,w))
        elif 2*j>k:
            strict.append((m,w))
    E = sum(w for _,w in strict)+sum(w for g in groups.values() for _,w in g)
    kept = strict[:] if cert else []
    cost = simple_cost = 0
    for t in sorted(set(groups)|{h^s for s in groups}):
        if t>(h^t):
            continue
        L,Q = groups[t],groups[h^t]
        a,b = len(L),len(Q)
        wl,wr = sum(w for _,w in L),sum(w for _,w in Q)
        simple_cost += min(wl,wr)
        edges = [(i,j) for i,(x,_) in enumerate(L,1)
                       for j,(y,_) in enumerate(Q,a+1) if not x&y]
        if not edges:
            if cert:
                kept.extend(L+Q)
        elif len(edges)==a*b:
            cost += min(wl,wr)
            if cert:
                kept.extend(L if wl>=wr else Q)
        else:
            sink = a+b+1
            ii = [0]*a+list(range(a+1,sink))+[i for i,j in edges]
            jj = list(range(1,a+1))+[sink]*b+[j for i,j in edges]
            cc = [w for _,w in L+Q]+[E+1]*len(edges)
            cap = csr_matrix((cc,(ii,jj)),shape=(sink+1,sink+1),dtype=np.int32)
            f = maximum_flow(cap,0,sink)
            cost += int(f.flow_value)
            if cert:
                res = cap-f.flow
                res.eliminate_zeros()
                reach = set(breadth_first_order(res,0,directed=True,return_predecessors=False))
                kept.extend(v for i,v in enumerate(L,1) if i in reach)
                kept.extend(v for j,v in enumerate(Q,a+1) if j not in reach)
    if cert:
        assert sum(w for _,w in kept)==E-cost
        assert all(m&s for i,(m,_) in enumerate(kept) for s,_ in kept[i:])
    return (E-cost,E,cost,E-simple_cost), kept

summary = Counter()
peak, best, gain = {}, {}, {}
for d in Ds:
    p = period[d]
    for k,arr in eligible_arrays(d):
        key = (p,k)
        z = int(arr.argmax())
        peak[key] = max(peak.get(key,(-1,)), (int(arr[z]),d,R[k][z]))
        at = np.flatnonzero(arr>=1025)
        summary[key,"D with eligible >=1025"] += int(bool(at.size))
        summary[key,"H with eligible >=1025"] += len(at)
        # Also test the largest eligible choice even if the screen suffices.
        if not at.size:
            at = [z]
        cache = {}
        for j in at:
            h = R[k][int(j)]
            if p<25:
                counts = [0]*p
                for x in pts(h):
                    counts[x%p] += 1
                sig = min(tuple(counts[i:]+counts[:i]) for i in range(p))
            else:
                sig = h
            if sig not in cache:
                cache[sig] = solve(d,h)[0]
                summary[key,"flows or elementary cover solves"] += 1
            v,e,c,base = cache[sig]
            assert e==arr[j]
            best[key] = max(best.get(key,(-1,)), (v,e,c,base,d,h))
            gain[key] = max(gain.get(key,(-1,)), (v-base,v,e,base,d,h))
            if v>=1025:
                result, kept = solve(d,h,True)
                print("WIN n=25 D",tuple(pts(d)),"H",tuple(pts(h)),
                      "optimum/eligible/cover/heavier",result,
                      "retain full masks",sorted(m for m,w in kept),flush=True)
                raise SystemExit
for key in sorted(peak):
    e,d,h = peak[key]
    v,e1,c,base,d1,h1 = best[key]
    result, kept = solve(d1,h1,True)
    assert result==(v,e1,c,base)
    gg,vv,ee,bb,d2,h2 = gain[key]
    print("period,k",key,
          "D and H over threshold",summary[key,"D with eligible >=1025"],
          summary[key,"H with eligible >=1025"],
          "distinct solves",summary[key,"flows or elementary cover solves"],
          "peak eligible",e,"D,H",tuple(pts(d)),tuple(pts(h)),
          "best tested (value,eligible,cover,heavier)",result,
          "D,H",tuple(pts(d1)),tuple(pts(h1)),
          "largest tested gain",gg,"(value,eligible,heavier)",(vv,ee,bb),
          "D,H",tuple(pts(d2)),tuple(pts(h2)),flush=True)
```


