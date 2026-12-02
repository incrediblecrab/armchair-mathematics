```python
from itertools import combinations
from collections import Counter
from math import comb

p = 23
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
bit = [1 << x for x in range(p+1)]
off = range(p, p*p)
anchor = p  # point (0,1); point ID = x + 23*y

def mask(xs):
    return sum(bit[x] for x in xs)

def axis_reps(k):
    seen = set()
    reps = []
    for tail in combinations(range(2,p), k-2):
        A = (0,1) + tail
        if mask(A) not in seen:
            reps.append(A)
            for u in range(1,p):
                UA = [(u*a) % p for a in A]
                for t in range(p):
                    seen.add(mask((a+t) % p for a in UA))
    assert len(seen) == comb(p,k)
    return reps

slope = []
for q in range(p*p):
    y,x = divmod(q,p)
    row = bytearray(p*p)
    for t in range(p*p):
        Y,X = divmod(t,p)
        row[t] = p if Y == y else (x-X)*inv[(y-Y)%p] % p
    slope.append(row)

# Independent search: fix an off-axis point, not an affine orbit of B.
# Any off-axis (x0,y0) moves to (0,1) by (x,y)->(x-x0*y/y0,y/y0),
# fixing the axis pointwise. Enumerate every B containing the required -A.
def capacities(A):
    k = len(A)
    base = A + (anchor,)
    forced = mask((-a)%p for a in A)
    extra = [s for s in range(p) if not forced & bit[s]]
    catalog = []
    for q in off:
        if q == anchor:
            continue
        slopes = [slope[q][t] for t in base]
        if max(Counter(slopes).values()) >= k:
            continue
        needed = mask(set(slopes) - {p}) & ~forced
        if needed.bit_count() <= 7-k:
            catalog.append((q,needed))
    best = 1
    profile = []
    for d in range(k,8):
        for add in combinations(extra,d-k):
            more = mask(add)
            allowed = forced | more | bit[p]
            pool = [q for q,need in catalog if need & ~more == 0]
            def extend(pool,chosen):
                nonlocal best
                best = max(best, len(chosen)-k)
                for i,q in enumerate(pool):
                    if len(chosen)-k + len(pool)-i <= best:
                        return
                    # A newly overfull line must pass through the new point.
                    if max(Counter(slope[q][t] for t in chosen).values()) >= k:
                        continue
                    nxt = [t for t in pool[i+1:] if allowed & bit[slope[q][t]]]
                    extend(nxt,chosen+(q,))
            extend(pool,base)
        profile.append(best)
    return tuple(profile)

C = {}
for k in range(3,8):
    reps = axis_reps(k)
    hist = Counter(capacities(A) for A in reps)
    C[k] = {d:max(row[d-k] for row in hist) for d in range(k,8)}
    print("k",k,"axis orbits",len(reps),"profiles",sorted(hist.items()),
          "universal capacities",C[k],flush=True)

# Forget the common axis orbit deliberately: use only each cell's global max.
# Use the FULL slack 22-sum(D) for E, covering every smaller E at once.
def budgets(r,lo,left):
    if r == 0:
        yield ()
    else:
        for d in range(lo,left//r+1):
            for tail in budgets(r-1,d,left-d):
                yield (d,)+tail

summary = [Counter() for _ in range(3)]
for k in range(3,12):  # nonplanarity -> r>=2 and rk<=22
    for r in range(2,22//k+1):
        best = [-1]*3
        counts = [0]*3
        worst = [None]*3
        for D in budgets(r,k,22):
            E = 22-sum(D)
            upper = []
            for i,d in enumerate(D):
                largest_other = max(D[:i]+D[i+1:])
                # From any other section j, the n_i off-axis points
                # give distinct directions outside BOTH i and j.
                n = 22-d-largest_other
                cap = C.get(k,{}).get(d,n)
                if d == k:
                    cap = min(cap,k)  # all candidates lie on the centroid line
                heights = r-2+E
                fiber = min(k,d-k+1)
                upper.append((n,min(n,cap),min(n,cap,heights*fiber)))
            for stage,V in enumerate(zip(*upper)):
                if min(V) < 1:
                    continue
                if sum(V)>best[stage]:
                    best[stage],worst[stage] = sum(V),D
                if sum(V)>=p-k:
                    counts[stage] += 1
                    summary[stage][k,r] += 1
        print("k,r",k,r,"required",p-k,
              "maxima [cross only,+capacity,+fiber]",best,
              "surviving sorted budgets",counts,"maximizers",worst)
print("remaining, with no axis-specific allocations:",
      [sum(s.values()) for s in summary])
print("unresolved after all checks:",dict(summary[-1]))
```
