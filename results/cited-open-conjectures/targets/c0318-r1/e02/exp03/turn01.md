```python
from itertools import combinations
from functools import cache, reduce
from operator import or_, and_
from collections import Counter
from math import comb

def C(k):
    return comb(2*k, k) // (k+1)

D = [(a,b) for a,b in combinations(range(6), 2) if 1 < b-a < 5]
full = (1 << len(D)) - 1

def chords(s):
    return tuple(d for i,d in enumerate(D) if s >> i & 1)

def crosses(e, f):
    (a,b), (c,d) = e, f
    return a < c < b < d or c < a < d < b

feasible = {s for s in range(full+1)
            if not any(crosses(e,f) for e,f in combinations(chords(s), 2))}
G = sorted(s for s in feasible if s.bit_count() in (2,3))
assert Counter(s.bit_count() for s in feasible) == {0:1, 1:9, 2:21, 3:14}

# Containment polynomial for a mask: triangulate each pocket once,
# from innermost chords out, leaving the exterior polygon untriangulated.
def containment(s):
    boundary = list(range(6))
    weight = 1
    for a,b in sorted(chords(s), key=lambda d: d[1]-d[0]):
        i,j = boundary.index(a), boundary.index(b)
        assert j-i >= 2
        weight *= C(j-i-1)
        del boundary[i+1:j]
    r = 6-len(boundary)
    return tuple(weight if k == r else 0 for k in range(6))

# Boolean inclusion-exclusion: crossing supersets have zero containment weight.
Q = {s: containment(s) for s in feasible}
W = {}
for s in feasible:
    supers = [(t, (-1)**((t^s).bit_count())) for t in feasible if t&s == s]
    W[s] = tuple(sum(sign*Q[t][k] for t,sign in supers) for k in range(6))
assert all(Q[s] == tuple(sum(W[t][k] for t in feasible if t&s == s)
                         for k in range(6)) for s in feasible)

def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return tuple(p)

def event(masks):
    return trim(sum(W[s][k] for s in masks) for k in range(6))

def extend(H, P, A):
    # Prepending a block changes the acceptance polynomial to H + P*A.
    out = [0]*max(len(H), len(P)+len(A)-1)
    out[:len(H)] = H
    for i,x in enumerate(P):
        for j,y in enumerate(A):
            out[i+j] += x*y
    return trim(out)

@cache
def sizes(H, P):
    A = (0,1)  # all-pass fallback: ear (6m,6m+2)
    ans = []
    for m in range(1,9):
        A = extend(H,P,A)
        n = 6*m+3
        v = sum(x*C(n-r-2) for r,x in enumerate(A))
        assert 0 <= v <= C(n-2)
        ans.append(v)
    return tuple(ans)

counts = Counter()
best = {}
ties = Counter()
for k in range(2,5):
    for gs in combinations(G,k):
        if any(not (a & b) for a,b in combinations(gs,2)):
            continue
        if reduce(or_,gs) in feasible:
            continue
        hits = [s for s in feasible if any(s&g == g for g in gs)]
        passes = [s for s in feasible if all(s&g for g in gs)
                  and not any(s&g == g for g in gs)]
        H,P = event(hits),event(passes)
        groups = ["all"]
        if not reduce(and_, hits+passes, full):
            groups.append("no_forced_local_chord")
        vals = sizes(H,P)
        for group in groups:
            counts[group,k] += 1
            for m in range(2,9):
                key = group,m
                v = vals[m-1]
                if key not in best or v > best[key][0]:
                    best[key] = (v,gs,H,P)
                    ties[key] = 1
                elif v == best[key][0]:
                    ties[key] += 1

print("eligible labelled lists by group and generator count:", dict(counts))
print("distinct (H,P) pairs:", sizes.cache_info().currsize)
for (group,m),(v,gs,H,P) in sorted(best.items()):
    star = C(6*m)
    print(group, "m",m, "n",6*m+3, "size",v, "star",star, "excess",v-star,
          "ties",ties[group,m], "generators",tuple(map(chords,gs)),
          "H,P (ascending coefficients)", H,P)
```
