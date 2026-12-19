```python
from collections import Counter, defaultdict
from fractions import Fraction
from time import monotonic

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def table(n, s, C):
    out = []
    for b in range(1, 7):
        r = (b*s) % n
        if r <= C:
            out.append((-r, b))
        if n-r <= C:
            out.append((n-r, b))
    return tuple(out)

def representatives(k):
    C = 3*(k+1)
    reps = {}
    # Two noncollinear relations imply n divides a nonzero determinant
    # of magnitude <=12C. Above 12C a nonempty table has rank one.
    # Reduce (c,b,q), c+bs=qn, to a primitive integer triple. Moving
    # (n,s) by (b,q) preserves this relation; every collinear relation
    # is then exactly an integer multiple of that primitive triple.
    # Some n' in [12C+1,12C+6] has the same residue mod b. For q>0,
    # s'>=(n'-C)/6; for b>2q, n'-2s'>=(n'-2C)/6. At either boundary
    # q=0 or b=2q the corresponding original gap is unchanged.
    # The empty table is realized by s=C+1,n=12C+1.
    for n in range(6*k+10, 12*C+7):
        for s in range(2*k+4, (n-2*k-2)//2+1):
            reps.setdefault(table(n,s,C), (n,s))
    assert () in reps
    return reps

def evaluate(n, s, k):
    d = 3*k+3
    target = 1 << d
    starts = (0,s,2*s)
    lengths = (k+2,k+1,k)
    D = [a+i for a,L in zip(starts,lengths) for i in range(L)]
    full = (1<<n)-1

    def rot(p,t):
        t %= n
        return ((p<<t)&full) | (p>>(n-t))

    # Nonempty anchors can be translated to contain point zero. Then
    # all pool holes lie in D-D; the possible shifts for a nonempty
    # pool hole lie in D-D-D. Equality of those shift labels involves
    # precisely the stated ranges |c|<=3(k+1), |b|<=6.
    w = {full:1}
    for a,L in zip(starts,lengths):
        pt = [sum(1<<((a+i-y)%n) for y in D) for i in range(L)]
        spans = Counter({full:1})
        for i in range(L):
            p = full
            for j in range(i,L):
                p &= pt[j]
                assert p == pt[i]&pt[j]
                spans[p] += 1 << max(0,j-i-1)
        nxt = defaultdict(int)
        for p,v in w.items():
            for q,z in spans.items():
                nxt[p&q] += v*z
        w = nxt
    assert sum(w.values()) == target and w.pop(full) == 1 and all(p&1 for p in w)

    buckets = defaultdict(list)
    for p,v in w.items():
        buckets[p.bit_count()].append((p,v))
    seen = set()
    anchors = []
    for m in sorted(buckets):
        if m < 3:
            continue
        for p,v in buckets[m]:
            if p not in seen:
                anchors.append((m,p))
                seen.update(rot(p,-i) for i in bits(p))
    eligible = {m:[item for j,items in buckets.items() if j>=m for item in items]
                for m,_ in set((m,0) for m,_ in anchors)}
    mass = {m:sum(v for q,v in items) for m,items in eligible.items()}
    bound = {m:1+m*v for m,v in mass.items()}
    peak, winner, over = 1, None, []
    cache = {}
    for m,p in sorted(anchors,key=lambda a:-bound[a[0]]):
        if bound[m] <= min(peak,target):
            continue
        u, prev = 1+mass[m], 1
        for i in bits(p^1):
            # Assign to first containing block of the anchor mask.
            forbidden = rot(prev,-i)
            key = (m,forbidden)
            if key not in cache:
                cache[key] = sum(v for q,v in eligible[m] if not q&forbidden)
            u += cache[key]
            prev |= 1<<i
        if u>peak:
            peak,winner = u,(m,tuple(bits(p)))
        if u>target:
            over.append((u,m,tuple(bits(p))))
    return peak,winner,over,max(bound.values(),default=1)

assert evaluate(27,9,2)[:2] == (364,(3,(0,8,9)))
begin = monotonic()
for k in range(2,8):
    reps = representatives(k)
    target = 1<<(3*k+3)
    print("start",k,"all spacing tables",len(reps),flush=True)
    by_rank = defaultdict(list)
    oversized = []
    coarse_pass = 0
    for T,(n,s) in reps.items():
        peak,winner,over,coarse = evaluate(n,s,k)
        rank = 0 if not T else 1+int(any(c*T[0][1] != b*T[0][0] for c,b in T))
        by_rank[rank].append((peak,n,s,winner,T))
        coarse_pass += coarse<=target
        if over:
            oversized.append((n,s,T,len(over),max(over)))
    print("k",k,"target",target,"coarse_pass",coarse_pass,
          "rank:(table_count,peak,representative,witness,table)",
          {r:(len(v),max(v)) for r,v in sorted(by_rank.items())},
          "global_peak_ratio",Fraction(max(row[0] for v in by_rank.values() for row in v),target),
          "oversized_tables",len(oversized),"examples",oversized[:6],
          "seconds",round(monotonic()-begin,1),flush=True)
    if monotonic()-begin>120:
        break
```
