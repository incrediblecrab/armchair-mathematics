```python
from collections import Counter, deque
import numpy as np

def rank(w):
    r = p = 0
    for b in w:
        p ^= int(b)
        r = 2*r + p
    return r

def divisors(n):
    return [p for p in range(1, n+1) if n % p == 0]

def fixed_counts(n, t, ds):
    # Forbid exactly the prefixes at which a rotation first falls below t.
    # Do not impose block structure, alignment, or a proposed period.
    w = format(t ^ (t >> 1), f"0{n}b")
    bits = format(t, f"0{n}b")
    go, fail, bad = [[-1, -1]], [0], [False]
    for i, b in enumerate(bits):
        if b == "0":
            continue
        v = 0
        for c in w[:i] + str(1-int(w[i])):
            k = int(c)
            if go[v][k] < 0:
                go[v][k] = len(go)
                go.append([-1, -1])
                fail.append(0)
                bad.append(False)
            v = go[v][k]
        bad[v] = True
    queue = deque()
    for b in (0, 1):
        v = go[0][b]
        if v < 0:
            go[0][b] = 0
        else:
            queue.append(v)
    while queue:
        v = queue.popleft()
        bad[v] |= bad[fail[v]]
        for b in (0, 1):
            u = go[v][b]
            if u < 0:
                go[v][b] = go[fail[v]][b]
            else:
                fail[u] = go[fail[v]][b]
                queue.append(u)

    live = [i for i in range(len(go)) if not bad[i]]
    idx = {s:i for i,s in enumerate(live)}
    m = len(live)
    i0, i1 = (np.array([idx.get(go[s][b], m) for s in live] + [m]) for b in (0,1))
    v = np.eye(m+1, dtype=object)
    v[m,m] = 0
    signed = v.copy()
    counts = {}
    for p in range(1,n+1):
        v = v[i0] + v[i1]
        signed = signed[i0] - signed[i1]
        if p in ds:
            # Closed walks count labeled p-bit words, not rotation classes.
            # After n letters the state is determined by the suffix alone,
            # hence each accepted periodic input has a unique closed walk.
            counts[p] = int(v.trace()), int(signed.trace())
    return counts

def interval(q,d):
    n = q*d
    A, B = "0"*(d-1)+"1", "0"*(d-2)+"11"
    lo, hi = rank(A+B*(q-1)), rank(B*q)
    ds = divisors(n)
    low, high = fixed_counts(n,lo,ds), fixed_counts(n,hi+1,ds)
    primitive = {}
    for p in ds:
        count = low[p][0] - high[p][0]
        balance = low[p][1] - high[p][1]
        # Independent check of both cardinality and weight balance for each
        # fixed-period slice, including periods not divisible by d.
        assert (count,balance) == ((d*(1 << (p//d)) if p%d == 0 else 0),0), (
            q,d,p,count,balance)
        proper = [s for s in primitive if p%s == 0]
        total = count - sum(primitive[s][0] for s in proper)
        odd = (count-balance)//2 - sum(primitive[s][1] for s in proper if (p//s)%2)
        assert 0 <= odd <= total and total%p == odd%p == 0
        primitive[p] = total,odd
    necklaces = sum(k//p for p,(k,j) in primitive.items())
    exempt = sum(j//p for p,(k,j) in primitive.items() if p<n)
    if n <= 14:
        direct = Counter()
        for x in range(1<<n):
            w = format(x,f"0{n}b")
            if lo <= min(rank(w[i:]+w[:i]) for i in range(n)) <= hi:
                p = next(p for p in ds if w == w[:p]*(n//p))
                direct[p,"all"] += 1
                direct[p,"odd"] += w[:p].count("1")%2
        assert all((direct[p,"all"],direct[p,"odd"]) == primitive[p] for p in ds)
    return necklaces, exempt, len(ds), hi-lo+1

small = {(q,d) for q in range(2,22) for d in range(3,33) if q*d <= 64}
extra = {(15,5),(21,5),(39,4),(40,4),(47,3),(53,3),(60,3),(8,23)}
show = extra | {(13,3),(5,8),(8,5),(10,4),(13,4),(16,3),(17,3),(19,3),(20,3)}
totals = Counter()
for q,d in sorted(small | extra):
    k,e,s,span = interval(q,d)
    totals["intervals"] += 1
    totals["divisor_slices"] += s
    if (q,d) in show:
        print(f"q={q} d={d} n={q*d} firsts={k} exempt={e} inclusive_rank_span={span}")
print("TOTAL",dict(totals))
```
