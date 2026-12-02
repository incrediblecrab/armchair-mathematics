```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import gcd

def norm(v, p):
    s = pow(next(x % p for x in v if x % p), -1, p)
    return tuple(x * s % p for x in v)

def directions(points, p):
    return {norm(tuple(y - x for x, y in zip(P, Q)), p)
            for P, Q in combinations(points, 2)}

# Check the ratio buckets against the full difference set, not just its size.
p = 37
H = [h for h in range(1, p) if pow(h, 12, p) == 1]
for bi, bj in [(0, 0), (3, 7)]:
    A = [(x, 0, 0) for x in [0] + H]
    X = [(bi*a % p, a, 0) for a in H]
    Y = [(bj*b % p, 0, b) for b in H]
    buckets = {}
    for x, a, _ in X:
        for y, _, b in Y:
            t = b * pow(a, -1, p) % p
            buckets.setdefault(t, set()).add((y-x)*pow(a, -1, p) % p)
    assert buckets == {t: {(t*bj-bi) % p} for t in H}
    mixed = {norm((s, -1, t), p) for t, slopes in buckets.items() for s in slopes}
    local1, local2 = directions(A+X, p), directions(A+Y, p)
    full = directions(A+X+Y, p)
    assert full == local1 | local2 | mixed
    assert len(set(A+X+Y)) == 37 and len(full) == 39
    print("control", (bi,bj), "occupied", (len(local1)-1,len(local2)-1),
          "external", len(mixed), "total", len(full), flush=True)

p = 41
inv = [0] + [pow(a, -1, p) for a in range(1, p)]

def axis_orbits(k):
    seen = set()
    for tail in combinations(range(2, p), k-2):
        A = (0, 1) + tail
        if A in seen:
            continue
        for a in A:
            for b in A:
                if a != b:
                    seen.add(tuple(sorted((x-a)*inv[(b-a) % p] % p for x in A)))
        yield A

def slope(P, Q):
    x, a = P
    y, b = Q
    return (x-y)*inv[(a-b) % p] % p if a != b else p

def small_caps(A, last=6):
    """Exact common-axis capacities through last, with an attaining core for each."""
    k = len(A)
    mu = sum(A)*inv[k] % p
    aset = set(A)
    stab = tuple(s for s in range(1,p)
                 if {(mu+s*(x-mu)) % p for x in A} == aset)
    anchor = (0,1)
    witness = (tuple((((1-s)*mu) % p,s) for s in stab)
               if mu in aset else (anchor,))
    records = [(len(witness), witness)]
    base = tuple(sorted(-x % p for x in A))
    free = sorted(set(range(p))-set(base))
    copies = {}
    for a in range(1,p):
        for x in range(p):
            key = tuple(sorted((x-z)*inv[a] % p for z in A))
            copies.setdefault(key, []).append((x,a))
    axis = tuple((x,0) for x in A)
    for d in range(k+1,last+1):
        best, witness = records[-1]
        for extra in combinations(free,d-k):
            B = tuple(sorted(base+extra))
            allowed = set(B) | {p}
            pool = [P for key in combinations(B,k) for P in copies.get(key,())
                    if P != anchor and slope(P,anchor) in allowed]
            if 1+len(pool) <= best:
                continue
            def extend(core, candidates):
                nonlocal best,witness
                if len(core)>best:
                    best,witness = len(core),core
                for j,P in enumerate(candidates):
                    if len(core)+len(candidates)-j <= best:
                        break
                    counts = Counter(slope(P,Q) for Q in axis+core)
                    if max(counts.values()) >= k:
                        continue
                    compatible = [Q for Q in candidates[j+1:] if slope(P,Q) in allowed]
                    extend(core+(P,), compatible)
            extend((anchor,),pool)
        records.append((best,witness))
    return records

catalog = {}
for k in range(3,6):
    table = {}
    for A in axis_orbits(k):
        records = small_caps(A)
        for d,(cap,W) in enumerate(records,k):
            pts = [(x,0) for x in A]+list(W)
            assert len(set(pts)) == k+cap
            assert len(directions(pts,p)) <= d+1
        table[A] = records
    catalog[k] = table
    hist = Counter(tuple(n for n,W in v) for v in table.values())
    print("axis catalog k =",k,"orbit count",len(table),
          "capacity signatures (d=k..6)",sorted(hist.items()),flush=True)

def budgets(k, r, left, lo):
    if not r:
        yield ()
        return
    for d in range(lo,left//r+1):
        for rest in budgets(k,r-1,left-d,d):
            yield (d,)+rest

def enough(D, caps, k):
    if min(caps)<1 or sum(caps)<p-k:
        return False
    # y_i=n_i+d_i; y_i+y_j<=40+k. Maximize sum with these upper
    # bounds, relaxing lower bounds (safe for a rejection).
    y = sorted((d+c for d,c in zip(D,caps)),reverse=True)
    pair = 40+k
    s = min(y[1], pair//2)
    return min(y[0],pair-s)+sum(min(s,z) for z in y[1:]) >= p-k+sum(D)

@lru_cache(None)
def external_cap(E, width, source):
    # At h external ratios, at most h*width targets and at most
    # E-h*(source-1) targets by Cauchy-Davenport.
    return max(min(h*width,E-h*(source-1)) for h in range(E+1))

def screen(D,k,sig):
    E,r = 40-sum(D),len(D)
    width = [min(k,d-k+1) for d in D]
    caps = [min(40-d-k, (k-1)*d, E+(r-2)*w,
                sig[d-k] if d-k<len(sig) else p)
            for d,w in zip(D,width)]
    if not enough(D,caps,k):
        return False,False
    # First layer cut: condition on a section j attaining the largest
    # fiber F. For each target section i, every other occupied ray
    # receives at most one target height from that particular source.
    for j in range(r):
        if j and D[j]==D[j-1]:
            continue
        for F in range(1,min(width[j],caps[j])+1):
            cc = []
            for i in range(r):
                w = min(F,width[i])
                if i==j:
                    c = (r-2)*w+external_cap(E,w,1)
                else:
                    c = sum(min(w,D[l]-F+1) for l in range(r) if l!=i and l!=j)
                    c += external_cap(E,w,F)
                cc.append(min(c,caps[i]))
            if enough(D,cc,k):
                return True,True
    return True,False

for k in range(3,11):
    if k in catalog:
        sigs = set(tuple(n for n,W in v) for v in catalog[k].values())
        sigs = [s for s in sigs if not any(t!=s and all(x<=y for x,y in zip(s,t))
                                           for t in sigs)]
    else:
        sigs = [(gcd(k-1,40),)]
    counts = {}
    examples = []
    for r in range(3,40//k+1):
        initial = capacity = layer = 0
        for D in budgets(k,r,40,k):
            initial += 1
            results = [screen(D,k,s) for s in sigs]
            capacity += any(a for a,b in results)
            if any(b for a,b in results):
                layer += 1
                if len(examples)<3:
                    examples.append((D,40-sum(D)))
        counts[r] = (initial,capacity,layer)
    print("k",k,"r:(all budgets, capacity survivors, first-layer survivors)",
          counts,"first survivors (D,E)",examples,flush=True)
```
