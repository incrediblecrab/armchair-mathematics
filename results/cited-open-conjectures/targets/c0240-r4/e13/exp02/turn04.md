```python
from collections import Counter
from itertools import combinations_with_replacement
from functools import lru_cache

ijk = list(combinations_with_replacement(range(9), 3))

def points(h, kind, m, a, b):
    if h == 4:
        return (0,m,2*m,3*m,*(1+i*m for i in range(4) if i != b),
                a,(a+2*m)%(4*m))
    tail = ((1,1+m,a,a+m,b+m,b+2*m) if kind == "3222"
            else (1,1+m,1+2*m,a,a+m,b))
    return (0,m,2*m,*(v%(3*m) for v in tail))

def signature(n, d):
    raw = bytes((d[i]+d[j]+d[k])%n for i,j,k in ijk)
    lab = bytes(dict.fromkeys(raw))
    return raw.translate(bytes.maketrans(lab,bytes(range(len(lab)))))

def indices(w):
    out = []
    while w:
        b = w & -w
        out.append(b.bit_length()-1)
        w ^= b
    return tuple(out)

def check(n, d):
    full = (1<<n)-1
    def shift(w,t):
        t %= n
        return ((w<<t)&full) | (w>>(n-t))
    # Enumerate just the 512 holes in D, keeping their GLOBAL masks.
    sub = [(0,full)]
    for v in d:
        s = sum(1<<((v-z)%n) for z in d)
        sub += [(x|(1<<v),p&s) for x,p in sub]
    weights = Counter(p for x,p in sub if p.bit_count() >= 3)
    witness = {}
    for x,p in sub:
        if p in weights and (p not in witness or x < witness[p]):
            witness[p] = x
    # Every mask containing shift 0 already has its entire global weight in D.
    anchors = [p for p in weights if p != full and
               p == min(shift(p,-t) for t in indices(p))]
    ordered = sorted(weights.items(),key=lambda z:(z[0].bit_count(),z[0]))
    best, over, unmatched = (0,), [], []
    for p in anchors:
        k = p.bit_count()
        pool = {}
        # Translate the list from D to each witness block. Equal masks
        # describe identical classes, not extra copies of those classes.
        for t in indices(p):
            for q,v in ordered:
                if q.bit_count() >= k:
                    s = shift(q,t)
                    if s in pool:
                        assert pool[s] == v
                    pool[s] = v
        size = sum(pool.values())
        if size > best[0]:
            best = (size,indices(witness[p]),indices(p))
        if size <= 512:
            continue
        masks = sorted(pool,key=lambda q:(q.bit_count(),q))
        remain = pool.copy()
        pairs = 0
        for i,q in enumerate(masks):
            for r in masks[i+1:]:
                if not remain[q]:
                    break
                if remain[r] and not q&r:
                    c = min(remain[q],remain[r])
                    remain[q] -= c
                    remain[r] -= c
                    pairs += c
        assert sum(remain.values()) == size-2*pairs
        over.append((size,pairs,indices(witness[p]),indices(p)))
        if size-pairs > 512:
            unmatched.append(over[-1])
    return best,len(anchors),over,unmatched

for kind in ("432","3222","3321"):
    h = 4 if kind=="432" else 3
    cache, by_order, by_bad_order = {}, {}, Counter()
    by_range = {}
    total_orbits = over_orbits = bad_orbits = 0
    worst, least_slack = (0,), (10**9,)
    for m in range(3 if h==4 else 4,37):
        n = h*m
        allowed = [x for x in range(n) if x%m not in (0,1)]
        params = ((a,j) for a in allowed for j in (0,3)) if h==4 else (
            (a,b) for a in allowed for b in allowed if a%m != b%m)
        mpeak = (0,)
        for a,b in params:
            d = points(h,kind,m,a,b)
            sig = signature(n,d)
            if sig not in cache:
                best,norb,over,bad = check(n,d)
                cache[sig] = best[0],bool(over)
                total_orbits += norb
                over_orbits += len(over)
                bad_orbits += len(bad)
                for size,pairs,x,p in over:
                    item = (size,pairs,m,a,b,x,p)
                    if size > worst[0]:
                        worst = item
                    slack = 512-(size-pairs)
                    if slack < least_slack[0]:
                        least_slack = (slack,item)
            value,is_over = cache[sig]
            if is_over:
                by_bad_order[n] += 1
            if value > mpeak[0]:
                mpeak = (value,m,a,b)
        by_order[n] = mpeak[0]
        for name,cond in (("all",True),("n>=20",n>=20),("m>=28",m>=28)):
            if cond and mpeak[0] > by_range.get(name,(0,))[0]:
                by_range[name] = mpeak
    print(kind,"peak pools by order",by_order,flush=True)
    print("ranges (size,m,a,b)",by_range,"labeled oversized tuples by n",dict(by_bad_order))
    print("signature reps",len(cache),"anchor translation orbits",total_orbits,
          "oversized orbits",over_orbits,"unresolved",bad_orbits,
          "largest (pool,greedy pairs,m,a,b,X,P)",worst,"least slack",least_slack,flush=True)
    for name in ("n>=20","m>=28"):
        size,m,a,b = by_range[name]
        d = points(h,kind,m,a,b)
        print(name,"D",sorted(d),"pool,X,P",check(h*m,d)[0],flush=True)
```
