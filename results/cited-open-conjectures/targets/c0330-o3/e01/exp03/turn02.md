```python
from itertools import combinations
from collections import Counter
import time

# Drop universal A vertices: deleting one reduces s by one and preserves
# the strict edge deficit. Stop at s=3, where the quoted theorem applies.
# For non-universal A, encode each A vertex by the nonempty set of hubs
# it misses. Anchor one present singleton type, or, if none, one double.
start = time.monotonic()
B = range(6)
P = list(combinations(B, 2))
N = 1 << 15
ALL = (1 << N) - 1
ids = [[i for i in B if x >> i & 1] for x in range(64)]
subs = [[y for y in range(64) if y & ~x == 0] for x in range(64)]
types = [x for x in range(1, 64) if x.bit_count() <= 2]
edge = {}
for i, (b,c) in enumerate(P):
    h = 1 << i
    edge[b,c] = (ALL // ((1 << h) + 1)) << h
Q = [ALL] * 64
for x in range(64):
    for bc in combinations(ids[x], 2):
        Q[x] &= edge[bc]
cost = []
raw = bytearray(N//8)
for k in range(16):
    for g in range(N):
        if g.bit_count() == k:
            raw[g >> 3] |= 1 << (g & 7)
    cost.append(int.from_bytes(raw, "little"))
hh = {(b,c): [(x,Q[x | 1<<b] & Q[x | 1<<c])
               for x in subs[63 ^ (1<<b | 1<<c)]] for b,c in P}

def incidence_patterns(h):
    # A missing A-b pair needs a common s-clique. It can replace missing
    # A vertices by at most five hubs, or a twin and at most one hub.
    if h == 1:
        states = {(1,)*d for d in range(6)}
    else:
        states = {tuple([1]*(i-r) + [2]*(j-r) + [3]*r)
                  for i in range(6) for j in range(i,6)
                  for r in range(i+1)}
    anchor = (1 << h)-1
    for b in range(h,6):
        nxt = set()
        for rows in states:
            s = len(rows)
            am = [sum(1<<j for j,z in enumerate(rows) if z >> i & 1)
                  for i in range(h)]
            U = [0]*(1<<h)
            for x in range(1,1<<h):
                U[x] = U[x & (x-1)] | am[(x & -x).bit_length()-1]
            # In the common clique for (anchor twin,b), substitute only
            # hubs from the anchor. Hence at most h rows can miss b.
            for d in range(h+1):
                for new in range(d+1):
                    for old in combinations(range(s), d-new):
                        mask = sum(1<<j for j in old) | (((1<<new)-1)<<s)
                        if not any((U[x] | mask).bit_count() <= x.bit_count()
                                   for x in subs[anchor]):
                            continue
                        r = list(rows)
                        for j in old:
                            r[j] |= 1<<b
                        r.extend([1<<b]*new)
                        nxt.add(tuple(sorted(r)))
        states = nxt
    return sorted(r for r in states if len(r) >= 4)

def check(rows, h):
    s = len(rows)
    M = [sum(1<<j for j,z in enumerate(rows) if z >> b & 1) for b in B]
    D = sum(z.bit_count() for z in M)
    anchor = (1<<h)-1
    # m>=10 means >=4 twins. Singleton-present versus double-only cases.
    ok = cost[min(15,D+(4 if h==1 else 0))]
    U = [0]*64
    for x in range(1,64):
        U[x] = U[x & (x-1)] | M[(x & -x).bit_length()-1]
    def feasible(t, allowed):
        f = allowed
        for b in ids[63 ^ t]:
            if M[b]:
                w = 0
                for x in subs[t]:
                    if (M[b] | U[x]).bit_count() <= x.bit_count():
                        w |= Q[x | 1<<b]
                f &= w
                if not f:
                    break
        return f
    ok = feasible(anchor, ok)
    if not ok:
        return 0,0
    F = {t: feasible(t, ok) for t in types if h==1 or t.bit_count()==2}
    for b,c in P:
        u = M[b] | M[c]
        if not u:
            continue
        w = edge[b,c]
        if u.bit_count() <= 1:
            w |= F.get(1<<b | 1<<c,0)
        for x,q in hh[b,c]:
            if (u | U[x]).bit_count() <= x.bit_count():
                w |= q
        ok &= w
        if not ok:
            return 1,0
    for b in B:
        for a in range(s):
            bit = 1<<a
            if not M[b] & bit:
                continue
            w = 0
            for x in subs[63 ^ (1<<b)]:
                if not U[x] & bit and (M[b] | U[x]).bit_count() <= x.bit_count():
                    w |= Q[x | 1<<b]
            for t,f in F.items():
                if f and t >> b & 1:
                    for x in subs[t ^ (1<<b)]:
                        if not U[x] & bit and (M[b] | U[x]).bit_count() <= 1+x.bit_count():
                            w |= f & Q[x | 1<<b]
            ok &= w
            if not ok:
                return 2,0
    return 3,ok

for h in (1,2):
    states = incidence_patterns(h)
    stages = Counter()
    surviving = Counter()
    examples = []
    for r in states:
        stage, ok = check(r,h)
        stages[len(r),stage] += 1
        if ok:
            surviving[len(r)] += ok.bit_count()
            if len(examples)<12:
                examples.append((r,(ok & -ok).bit_length()-1))
    print("anchor size:",h,
          "; row-pattern counts by s [fail anchor/budget, fail hub-hub, fail A-hub, pass]:")
    for s in sorted({len(r) for r in states}):
        print(s,[stages[s,i] for i in range(4)])
    print("surviving (row multiset, labeled hub mask) counts:", sorted(surviving.items()))
    print("first survivors:",examples)
print("elapsed:",round(time.monotonic()-start,2))
```
