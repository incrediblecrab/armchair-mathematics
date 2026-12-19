```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt

# Refine the same deletion-reduced search. Bound the total negative correction
# on the required simple, direct nonbridges, respecting endpoint capacities.
M = 10**14
Q = M*M

@lru_cache(None)
def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

a2, A2 = inv(2)
leaf = M-a2

@lru_cache(None)
def weight(d):
    a, A = inv(d)
    return a2-A, A2-a

def profiles(n, total, low, high):
    if n == 1:
        if low <= total <= high:
            yield (total,)
        return
    for d in range(max(low,total-(n-1)*high), min(high,total//n)+1):
        for rest in profiles(n-1,total-d,d,high):
            yield (d,)+rest

@lru_cache(None)
def component_caps(b, c):
    # Removing t branch-to-branch bridges leaves t+1 components, each
    # a singleton or of size >=3. A feasible partition gives an upper
    # bound on the number of cyclic neighbors of each vertex.
    def parts(n, low):
        if not n:
            yield ()
        for x in range(low,n+1):
            if x != 2:
                for rest in parts(n-x,x):
                    yield (x,)+rest
    out = []
    for sizes in parts(b,1):
        t = len(sizes)-1
        e = b+c-1-t
        if sum(comb(s,2) for s in sizes) >= e:
            out.append((e, tuple(s-1 for s in sizes for _ in range(s))))
    return sorted(out)

def min_nonbridges(ds,c):
    for e, caps in component_caps(len(ds),c):
        # Matching the largest degrees to the largest caps maximizes sum min.
        if sum(min(d,a) for d,a in zip(ds,caps)) >= 2*e:
            return e
    return None

def correction(ds,e):
    b = len(ds)
    w = [weight(d)[0] for d in ds]
    # Bound 1: even without degree constraints, e distinct pairs are needed.
    simple = sum(sorted(x*y for x,y in combinations(w,2))[:e])
    # Bound 2: select the lightest 2e stubs, respecting degree capacities.
    # On a fixed selection, pairing opposite ranks minimizes the product sum.
    stub = [x for x,d in zip(w,ds) for _ in range(min(b-1,d))][:2*e]
    assert len(stub) == 2*e
    capacity = sum(stub[i]*stub[-1-i] for i in range(e))
    # Bound 3: at each vertex take its cheapest distinct neighbors. Convex
    # separable minimization with only the sum of cyclic degrees prescribed:
    # take the cheapest 2e marginal costs. Each real edge would be counted twice.
    marginal = sorted(w[i]*w[j] for i in range(b)
                      for j in [j for j in range(b) if j != i][:ds[i]])
    local = sum(marginal[:2*e])
    return max(2*simple, 2*capacity, local)

closest = None
for k in range(18,36):
    count = Counter()
    remaining = []
    for b in range(5,2*k//3+1):
        for p in range(max(0,k-comb(b,2)),k-b-3):
            c = k-p-b+1
            j = (1+isqrt(1+8*c))//2
            j += comb(j,2) < c
            for ds in profiles(b,2*k-p,3,b-1+p):
                if sum(max(0,d-b+1) for d in ds) > p:
                    continue
                count["profiles"] += 1
                w = [weight(d)[1] for d in ds]
                U = sum(d*x*x for d,x in zip(ds,w)) + p*leaf**2
                if p:
                    U += 2*leaf*sum(w[-p:])
                threshold = (max(p,ds[-1])-2)*Q
                if U-2*(c+j)*weight(ds[0])[0]**2 <= threshold:
                    continue
                count["reach refined screen"] += 1
                e = min_nonbridges(ds,c)
                if e is None:
                    count["impossible components"] += 1
                    continue
                gap = U-correction(ds,e)-threshold
                if closest is None or gap > closest[0]:
                    closest = (gap,k,ds,p,c,e)
                if gap <= 0:
                    count["refined leaf exclusion"] += 1
                    continue
                count["left"] += 1
                if len(remaining) < 3:
                    remaining.append((ds,p,c,e,gap))
    print("k",k,dict(count),flush=True)
    if remaining:
        print("first remaining (ds,p,c,min cyclic edges,upper slack times Q):",
              remaining,flush=True)
print("largest refined upper slack, in units 1/"+str(Q)+", with k,ds,p,c,e:",
      closest,flush=True)
```
