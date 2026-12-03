```python
# Exact two-size recurrence. D[a,d] means the relaxation retains a
# packing of a minimal singletons and d minimal pairs, not realizability.
def pair_table(s, K):
    D = {}
    for N in range(2*K + 1):
        for a in range(min(s, N) + 1):
            if (N-a) % 2:
                continue
            d = (N-a)//2
            if a+d > K:
                continue
            if d == 0:
                D[a,d] = True
                continue
            # A shift in a pair creates a mandatory new singleton.
            # Lose p old singletons and q other pairs; t surviving
            # pairs can shrink. Only the least feasible q per p matters.
            opts = []
            for p in range(a+1):
                for q in range(d):
                    h = d-1-q
                    if any(D.get((a+1-p+t, h-t), False)
                           for t in range(h+1)):
                        opts.append((p,q))
                        break
            cap = (s-1)*a
            inf = 10**6
            # Cost = minimum pair losses using at most u singleton losses.
            costs = [0]*(cap+1)
            for _ in range(2*d):
                costs = [min((q+costs[u-p] for p,q in opts if p<=u),
                             default=inf) for u in range(cap+1)]
            D[a,d] = costs[cap] <= (s-2)*d
    return D

for s in (2,3,4,5):
    D = pair_table(s, 40)
    caps = []
    for a in range(s+1):
        ds = [d for d in range(41-a) if D[a,d]]
        assert ds == list(range(max(ds)+1))
        caps.append(max(ds))
    print("s =",s,"pair caps indexed by singleton count:",caps)
    if s==5:
        print("implied support lower bound for 26 blocks:",
              min(3*26-2*a-d for a,d in enumerate(caps)))
```
