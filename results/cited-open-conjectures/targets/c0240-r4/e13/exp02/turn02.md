```python
from collections import Counter
from itertools import combinations_with_replacement
from time import monotonic

IJK = list(combinations_with_replacement(range(9), 3))

def points(kind, m, a, b):
    if kind == "432":
        return 4*m, (0,m,2*m,3*m,*(1+j*m for j in range(4) if j != b),
                     a,(a+2*m)%(4*m))
    tail = ((1,1+m,a,a+m,b+m,b+2*m) if kind == "3222"
            else (1,1+m,1+2*m,a,a+m,b))
    return 3*m, (0,m,2*m,*(v%(3*m) for v in tail))

def signature(n, d):
    raw = bytes((d[i]+d[j]+d[k])%n for i,j,k in IJK)
    labels = bytes(dict.fromkeys(raw))
    return raw.translate(bytes.maketrans(labels,bytes(range(len(labels)))))

def census(n, d):
    p0 = sum(1 << (-u%n) for u in d)
    single = {v:sum(1 << ((v-z)%n) for z in d)
              for v in {(z-u)%n for z in d for u in d}}
    weights, used = Counter(), 0
    for u in d:
        local = {(1<<n)-1:1}
        for z in d:
            mask = single[(z-u)%n]
            add = {}
            for q,v in local.items():
                s = q & mask
                if s.bit_count() >= 3:
                    add[s] = add.get(s,0)+v
            for s,v in add.items():
                local[s] = local.get(s,0)+v
        for q,v in local.items():
            if not q & used:
                weights[q] += v
        used |= 1 << (-u%n)
    anchors = {q & p0 for q in weights if (q & p0).bit_count() >= 3}
    peaks, over, fail = {}, 0, []
    rows = [(q,q.bit_count(),v) for q,v in weights.items()]
    for p in sorted(anchors):
        k = p.bit_count()
        pool = [(q,v) for q,j,v in rows if j >= k and q&p]
        size = sum(v for q,v in pool)
        peaks[k] = max(peaks.get(k,0),size)
        if size <= 512:
            continue
        over += 1
        left = dict(sorted(pool,key=lambda kv:(kv[0].bit_count(),kv[0])))
        edges = 0
        for q in left:
            if left[q]:
                for r in left:
                    if left[r] and not q&r:
                        c = min(left[q],left[r])
                        left[q] -= c
                        left[r] -= c
                        edges += c
                        if not left[q] or size-edges <= 512:
                            break
            if size-edges <= 512:
                break
        if size-edges > 512:
            fail.append((size,edges,tuple(i for i in range(n) if p>>i&1)))
    return peaks,over,fail,len(anchors)

for kind in ("432","3222","3321"):
    start = monotonic()
    cache = {}
    top, excess, bad, nt, na = {}, [], [], 0, 0
    for m in range(3 if kind=="432" else 4,37):
        n = m*(4 if kind=="432" else 3)
        allowed = [a for a in range(n) if a%m not in (0,1)]
        params = ((a,j) for a in allowed for j in (0,3)) if kind=="432" else (
            (a,b) for a in allowed for b in allowed if a%m != b%m)
        mpeak = 0
        for a,b in params:
            _,d = points(kind,m,a,b)
            sig = signature(n,d)
            nt += 1
            if sig not in cache:
                peaks,over,fail,count = census(n,d)
                cache[sig] = max(peaks.values())
                na += count
                for k,v in peaks.items():
                    if v > top.get(k,(0,))[0]:
                        top[k] = (v,m,a,b)
                if over:
                    excess.append((m,a,b,over))
                if fail:
                    bad.append((m,a,b,fail))
            mpeak = max(mpeak,cache[sig])
        if m in (8,10,20,27,36):
            print("through",kind,m,"types",len(cache),"peak at this m",mpeak,
                  "seconds",round(monotonic()-start,1),flush=True)
    print("TOTAL",kind,"tuples",nt,"types",len(cache),"anchor masks",na,
          "peak (pool,m,a,b) by k",dict(sorted(top.items())),
          "oversized types/anchors",len(excess),sum(t[-1] for t in excess),
          "unmatched types",len(bad),"examples",bad[:5],flush=True)
```
