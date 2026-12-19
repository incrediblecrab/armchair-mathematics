```python
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import and_
import sympy as S

d, t, k, q, L = S.symbols("d t k q L", integer=True)
C2 = lambda x: x * (x - 1) / 2
m = d + t + 1
N = C2(m) - m + q + 1
R = (t - 1)*d + C2(t) + q
assert S.expand(N - C2(d+1) - R) == 0
assert S.expand(2*((m-k)*d + C2(k-1) + 1 - N)
                - ((d-k+1)*(d-k+2) - t*(t-1) - 2*q + 2)) == 0
phi = 2*L**2 - (L-2)*(t+4) - t*(t-1) - 2*q
print("convexity endpoints:", S.expand(phi.subs(L, 2)), S.expand(phi.subs(L, t-1)))
print("mandatory-degree numerator surplus over (t-2)d:",
      S.expand(2*R - t*d - 2*L**2 - (t-L)*(t-1) - (t-2)*d))
print("8 times clique-cost gap:", S.expand(d*(d-2) - 8*(d-6)))
print("2 times small-cover contradiction margin at d=t+4:",
      S.expand((2*R-t*d-2*t*(t-1)).subs(d, t+4)))
print("large-t excess at d=t+4:", S.expand((t-2)*(t+4) - (t**2+t-2*q)))

def ak(k):
    if k == 5:
        return 5
    return (3 * 2**(k//2-1) if k % 2 == 0 else 2**(k//2+1)) - 2

def saving(k, m):
    return (m+4)//6 if k == 5 else m//ak(k)

small = []
for m in range(5, 8):
    for d in range(1, m):
        t = m-1-d
        if t >= 4 and comb(m-1, 2)+saving(5, m) <= (m-5)*d+comb(4, 2)+1:
            small.append((m,d,t))
print("k=5, m<=7, anchored profiles:", small)

# t<=8-2q and q>=1, from the last symbolic identity.
pairs = [(t,d) for t in range(4,7)
         for d in range(t+4, (t*t+t-2)//(t-2)+1)]
print("coarse (t,d):", pairs)
profiles = []
for t,d in pairs:
    m = d+t+1
    for k in range(5,m+1):
        if m < ak(k):
            continue
        q = saving(k,m)
        R = (t-1)*d + comb(t,2) + q
        if (comb(m-1,2)+q > (m-k)*d+comb(k-1,2)+1
                or 2*R > 2*t*t+t*d):
            continue
        ss = [s for s in range(4,t+1) if 2*R <= (s+t)*d]
        print("anchored (k,m,t,d,q,R), W-degree survivors s:", (k,m,t,d,q,R), ss)
        for s in ss:
            for f in range((2*R-t*d+1)//2, t*t+1):
                profiles.append((k,m,t,d,s,R,f))
print("profiles (k,m,t,d,s,R,f):", profiles)
assert all((t,s)==(4,4) and f in (15,16) for k,m,t,d,s,R,f in profiles)

# Verify directly in the target that every edge belongs to a K_{s+2}.
for k,s in sorted({(k,s) for k,m,t,d,s,R,f in profiles}):
    E = {(i,j) for i,j in combinations(range(k+s),2) if i<s or j==i+1}
    covered = set()
    for clique in combinations(range(k+s),s+2):
        es = set(combinations(clique,2))
        if es <= E:
            covered |= es
    assert covered == E
    print("target (k,s), edges certified:", (k,s), len(covered))

# Fix a marked four-cover {0,1,2,3}; no F-edge can lie in {4,5,6,7}.
potential = [(u,w) for u,w in combinations(range(8),2) if u<4]
all4 = [x for x in range(256) if x.bit_count()==4]
base = [0]*8
for u,w in potential:
    base[u] |= 1<<w
    base[w] |= 1<<u
Fs = {15:[],16:[]}
for f in Fs:
    degrees_ok = Counter()
    for removed in combinations(potential, len(potential)-f):
        adj = base.copy()
        for u,w in removed:
            adj[u] ^= 1<<w
            adj[w] ^= 1<<u
        if max(x.bit_count() for x in adj)>4:
            continue
        es = [(u,w) for u,w in potential if adj[u] & (1<<w)]
        ep = [(1<<u)|(1<<w) for u,w in es]
        covers = [c for c in all4 if all(c&e for e in ep)]
        M = reduce(and_,covers)
        degrees_ok[M.bit_count()] += 1
        if M == 0:
            Fs[f].append((adj,es,ep,covers))
    print("f, marked F counts by |M|:", f, sorted(degrees_ok.items()))

# Every spoke mask is a subset of some four-cover. Enumerate exactly,
# modulo permutation of A, with total deficit 4d-h <= 4d-2(R-f).
for k,m,t,d,s,R,f in profiles:
    slack = t*d-2*(R-f)
    assert 0 <= slack <= 2
    raw = 0
    hist = Counter()
    for adj,es,ep,covers in Fs[f]:
        partial = [x for x in range(256) if 1 <= 4-x.bit_count() <= slack
                   and any(x&c == x for c in covers)]
        # For an F-edge, record all common G-neighbors in W, excluding endpoints.
        cw = [(255 & ~(adj[u]|adj[w]|e)).bit_count() for (u,w),e in zip(es,ep)]
        for j in range(slack+1):
            for sub in combinations_with_replacement(partial,j):
                if sum(4-x.bit_count() for x in sub)>slack:
                    continue
                for full in combinations_with_replacement(covers,d-j):
                    masks = full+sub
                    raw += 1
                    if any(adj[w].bit_count()+sum((x>>w)&1 for x in masks)>d
                           for w in range(8)):
                        continue
                    # Exact common-neighbor count for each repaired pair:
                    # v, the W intersection, and the anchors avoiding both ends.
                    # It is independent of every still-unspecified edge of G[A].
                    worst = min(1+c+sum((x&e)==0 for x in masks)
                                for e,c in zip(ep,cw))
                    hist[worst] += 1
    print("(k,m,d,f), slack, raw mask multisets, degree-feasible by minimum common neighbors:",
          (k,m,d,f), slack, raw, sorted(hist.items()))
    assert not any(common >= s for common in hist)
```
