```python
from collections import Counter
from functools import cache
from itertools import combinations

p = 19
divs = (1, 2, 3, 6, 9, 18)

@cache
def ratio_min(a, b):
    # Kneser's bound for the quotient of two subsets of F_19^*.
    return min(d * ((a+d-1)//d + (b+d-1)//d - 1) for d in divs)

@cache
def parts(n, hi):
    if n == 0:
        return ((),)
    return tuple((j,)+v for j in range(1, min(n,hi)+1)
                 for v in parts(n-j, j))

def profiles(r, s):
    choices = sorted((sum(v),v) for n in range(1,20-r-s+1) for v in parts(n,r))
    def visit(rem, left, start, acc):
        if not left:
            if not rem:
                yield acc
            return
        for i in range(start,len(choices)):
            n,v = choices[i]
            if n*left > rem:
                break
            yield from visit(rem-n,left-1,i,acc+(v,))
    yield from visit(19-r,s,0,())

@cache
def pair_layers(v, w):
    # At height h, count quotient rays forced to cost >= h by this pair.
    return tuple(max((ratio_min(sum(x>=i for x in v),sum(y>=j for y in w))
                      for i in range(1,v[0]+1) for j in range(1,w[0]+1)
                      if i+j-1>=h), default=0) for h in range(1,v[0]+w[0]))

@cache
def increments(n, budget):
    if not n:
        return ((),)
    return tuple((i,)+u for i in range(budget+1) for u in increments(n-1,budget-i))

# If A embeds into a k-slope target, normalize one embedding to the identity.
# Count all affine embeddings; this bounds the number of off-axis points.
@cache
def axis_cap(r,k):
    if k > r+1:
        return 19
    best = 0
    for extra in combinations(range(2,19),r-2):
        A = (0,1)+extra
        for added in combinations(sorted(set(range(19))-set(A)),k-r):
            K = set(A+added)
            number = sum(all((u+(v-u)*t)%19 in K for t in extra)
                         for u in K for v in K if u!=v)
            best = max(best,number)
    return best

def calculate(r,s):
    stages = Counter()
    retained_sizes = Counter()
    biggest = 0
    for P in profiles(r,s):
        stages["profiles"] += 1
        ns = tuple(map(sum,P))
        ms = tuple(v[0] for v in P)
        base = tuple(r+m-1 for m in ms)
        slack = 18-sum(base)
        if slack<0:
            continue
        layers = [(i,j,pair_layers(P[i],P[j])) for i,j in combinations(range(s),2)]
        if sum(max(0,max((q[h] if h<len(q) else 0) for i,j,q in layers)-(s-2))
               for h in range(max(len(q) for _,_,q in layers)))>slack:
            continue
        stages["weighted_pair_bound"] += 1
        good = 0
        for delta in increments(s,slack):
            k = tuple(x+y for x,y in zip(base,delta))
            e = 18-sum(k)
            if any(n>e+(s-2)*m or n>axis_cap(r,t) for n,m,t in zip(ns,ms,k)):
                continue
            if any(P[i]==P[i+1] and k[i]>k[i+1] for i in range(s-1)):
                continue
            if s==3 and any(k[i]==r and ns[i]*(ns[j]-e)>ns[j]
                            for i in range(s) for j in range(s) if i!=j):
                continue
            need = [0]*(2*r-1)
            for i,j,q in layers:
                for h,number in enumerate(q,1):
                    inside = sum(k[l]>=h for l in range(s) if l!=i and l!=j)
                    need[h-1] = max(need[h-1],number-inside)
            if sum(need)<=e:
                good += 1
        if good:
            stages["profiles_with_allocation"] += 1
            stages["internal_allocations"] += good
            retained_sizes[ns] += 1
            biggest = max(biggest,max(map(len,P)))
    print((r,s), dict(stages), "max_levels_on_ray",biggest,
          "size_patterns",sorted(retained_sizes.items()),flush=True)

for r,s in ((3,3),(3,4),(3,5),(3,6),(4,3),(4,4),(5,3),(6,3)):
    calculate(r,s)
```

