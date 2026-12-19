```python
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter, deque
from math import isqrt

# Tighten the run certificate so losses 2..6 can be compared with the
# exact loss-1 optimum, not just with zero.
Q = 10**15
@lru_cache(None)
def edge(a, b):
    if a == b:
        return F(0)
    return F((isqrt(Q*Q//a) + 1 - isqrt(Q*Q//b))**2, Q*Q)

@lru_cache(None)
def per_cycle_edge(D):
    B = max(edge(a,b) * F((a-2)*(b-2), a+b-4)
            for a in range(3,D+1) for b in range(a,D+1))
    # Each chord-bearing vertex's total chord charge is <=B. Put half
    # its budget on each of its two cycle edges. A (2,D) edge cannot
    # get two half-budgets; an edge getting both has smaller endpoint >=3.
    return max(edge(2,D) + B/2, edge(3,D) + B)

for j in range(2,7):
    # For a minimal oversaving packing put q=T-2j. Its weights w>=q.
    # If q=1, coverage <= sum(w + [w even]) <= T+j, so n<=5j+2.
    # If q>=2 and there are p>=2 arcs, coverage <= T+p(2-q),
    # so n<=2T+p(2-q)<=4j+4. A full covered run needs n<=6j+1.
    cutoff = max(5*j+2, 4*j+4, 6*j+1)//2*2
    small = cutoff * per_cycle_edge(2*j+2) / (2*j)
    # Across runs, assign the actual cycle-edge cost to the run of its
    # higher-degree endpoint; each half-budget stays with its own run.
    large = max((3*t+2)*per_cycle_edge(t+2)/t for t in range(1,2*j+1))
    lower = j*(1-max(small,large))
    assert lower > 1
    print("loss", j, "all even orders: R-radius >=", int(1000*lower), "/1000")

# At loss 1, n>=10 implies packing weight <=2 and no full covered run.
# A single run has length <=6, so enumerate its chords in vertices 0..6.
# With two runs each has packing weight 1: it contains either one span-2
# chord or two span-2 chords with consecutive starts. All degrees <=3
# and each run contributes at most four (2,3) edges.
def cycle(n):
    return [(v, (v+1)%n) for v in range(n)]

def score(n, chords):
    edges = cycle(n) + list(chords)
    d = Counter(v for e in edges for v in e)
    assert max(d.values()) <= 4
    pairs = Counter(tuple(sorted((d[a], d[b]))) for a,b in edges)
    p,q,r = (pairs[e] for e in ((2,3),(2,4),(3,4)))
    return (10*p+9*q+7*r, -6*q, -4*r, -4*p)  # 12S in basis 1,sqrt2,sqrt3,sqrt6

@lru_cache(None)
def sign(v):
    if not any(v):
        return 0
    q = 10**12
    while True:
        lo = hi = q*v[0]
        for c,p in zip(v[1:],(2,3,6)):
            b = isqrt(p*q*q)
            lo += c*b + min(c,0)
            hi += c*b + max(c,0)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        q *= q

def cmp(x,y):
    return sign(tuple(a-b for a,b in zip(x,y)))

def record(best,n,ch):
    v = score(n,ch)
    labels = ["all"]
    if not set.intersection(*(set(e) for e in ch)):
        labels.append("no_common_hub")
    for key in labels:
        if key not in best or cmp(v,best[key][0]) > 0:
            best[key] = v, ch

def subsets(es):
    for mask in range(1,1<<len(es)):
        yield tuple(e for i,e in enumerate(es) if mask>>i & 1)

local = {}
for ch in subsets([(a,b) for a in range(7) for b in range(a+2,min(7,a+4))]):
    covered = {v for a,b in ch for v in range(a,b)}
    if covered != set(range(max(covered)+1)):
        continue
    dp = [0]*7
    for b in range(1,7):
        dp[b] = max([dp[b-1]] + [dp[a]+b-a-1 for a,z in ch if z==b])
    if dp[-1] <= 2:
        record(local,10,ch)
two_run_upper = (80,0,0,-32)
for label,(value,ch) in local.items():
    assert cmp(value,two_run_upper)>0
    print("n>=10",label,"maximum possible 12S coefficients",value,"local chords",ch)

def radius(n,ch):
    adj = [[] for _ in range(n)]
    for a,b in cycle(n)+list(ch):
        adj[a].append(b)
        adj[b].append(a)
    if max(map(len,adj))>4:
        return 0  # cannot have actual loss one
    result = n
    for s in range(n):
        d = [-1]*n
        d[s] = 0
        queue = deque([s])
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if d[u]<0:
                    d[u] = d[v]+1
                    queue.append(u)
        result = min(result,max(d))
    return result

for n in (4,6,8):
    best = {}
    es = [(a,b) for a in range(n) for b in range(a+1,n)
          if 2 <= min(b-a,n-b+a) <= 3]
    for ch in subsets(es):
        if radius(n,ch)==n//2-1:
            record(best,n,ch)
    print("small n",n,"exact loss-1 maxima",best)
for n in (10,24,48,96):
    for label,(v,ch) in local.items():
        assert radius(n,ch)==n//2-1 and score(n,ch)==v
print("Both local bounds attained at all four checked orders.")
```
