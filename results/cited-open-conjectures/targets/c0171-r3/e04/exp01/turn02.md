```python
from functools import lru_cache
from itertools import product
from math import isqrt
from collections import Counter

# Generate width words directly: keep both boundary layers; cap each
# intervening run of ordinary layers at three (two degree-two collars).
def compositions(n, parts):
    if parts == 0:
        if n == 0:
            yield ()
        return
    for j in range(1, n-parts+2):
        for tail in compositions(n-j, parts-1):
            yield (j,) + tail

def width_words(k):
    yield (1, 1+k)                         # r=1
    for t in range(k+1):
        yield (1, 2+k-t, 1+t)              # r=2
    for f in range(k+1):
        for p in range(k-f+1):
            for t in range(k-f-p+1):
                rem = k-f-p-t
                for b in range(rem+1):
                    for extras in compositions(rem, b):
                        for gaps in product(range(4), repeat=b+1):
                            middle = []
                            for j,g in enumerate(gaps):
                                middle.extend([2]*g)
                                if j<b:
                                    middle.append(2+extras[j])
                            yield (1,2+f,*middle,2+p,1+t)

P = 10**8
@lru_cache(None)
def cost(lo,hi):
    if lo >= hi:
        return 0
    # Rigorous upper bound, scaled by P^2, on the energy charged
    # to the lower-degree end of one edge.
    a,b = isqrt(P*P//lo),isqrt(P*P//hi)
    return (a + (a*a*lo != P*P) - b)**2

@lru_cache(None)
def vertex_cap(degcap,groups,root):
    # groups: (available neighbors, minimum taken, maximum neighbor degree).
    # All actual neighbor tuples are included; cross-vertex consistency relaxed.
    best = -1
    for take in product(*(range(low,num+1) for num,low,H in groups)):
        d = sum(take)
        if not (2 <= d <= degcap) or (root and d != degcap):
            continue
        best = max(best, sum(x*cost(d,H) for x,(_,_,H) in zip(take,groups)))
    return max(0,best)

def envelope(w,k):
    r = len(w)-1
    if r == 1:                             # root universal
        maxima = [w[1], min(k+2,w[1])]
    cap = []
    for i,W in enumerate(w):
        A = w[i-1] if i else 0
        if 1<i<r and W==2:
            A -= 1                         # two nonempty disjoint parent sets
        B = W-1 if not(W==2 and 2<=i<=r-2) else 0
        C = w[i+1] if i<r else 0
        if 0<i<r-1:
            C -= 1                         # no parent hits every child
        cap.append((A,B,C))
    D = [min(k+2,sum(c)) for c in cap]
    total = 0
    for i,(W,(A,B,C)) in enumerate(zip(w,cap)):
        gp = ((A,int(i>0),D[i-1] if i else 1),
              (B,0,D[i]),
              (C,int(i==0 or (0<i<r-1 and W==2)),D[i+1] if i<r else 1))
        nonleaf = vertex_cap(D[i],gp,i==0)
        if i==0:
            total += cost(1,D[1]) if w[1]==1 else nonleaf
            continue
        # A non-root leaf has exactly its one parent as neighbor.
        leaf = cost(1,D[i-1])
        quota = W-(2 if i<r-1 else 1 if i==r-1 else 0)
        total += W*nonleaf + quota*max(0,leaf-nonleaf)
    return total

for k in range(1,6):
    count = survivors = 0
    high = (-1,None)
    by_blocks = Counter()
    for w in width_words(k):
        count += 1
        score = envelope(w,k)
        if score > high[0]:
            high = (score,w)
        if score > k*P*P:
            survivors += 1
            by_blocks[sum(a>2 for a in w[1:-1])] += 1
    print("k",k,"compressed words",count,"not rejected",survivors,
          "by number of wide interior layers",dict(sorted(by_blocks.items())),
          "maximum certified upper bound",f"{high[0]}/{P*P}",
          "at",high[1],flush=True)
```
