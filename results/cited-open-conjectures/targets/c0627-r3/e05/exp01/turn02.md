```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

profiles = [(23,2,0),(22,3,0),(21,3,1),(20,4,1),(19,4,2),(18,7,0),
            (18,5,2),(17,8,0),(16,8,1),(15,9,1),(13,12,0)]

# Two disjoint zero triples settle the sequence. Among the remaining 19 terms
# a zero sum in C3^5 x C9 (D=19) has length 9 or 18. In the latter block a
# proper nonempty zero in C3^5 x C3 (D=13) has length 3,6,9,12,or 15.
# Taking its complement if necessary gives 9,12,or 15, which suffices.
# Thus search a triple-free core: either all 25, or the 22 after deleting
# one zero triple. At 22, either a 12-zero or a 15-zero settles the original.
cases = set()
for p in profiles:
    cases.add((p,(15,)))
    for t in ((3,0,0),(0,3,0),(0,0,3),(1,1,1)):
        if all(x>=y for x,y in zip(p,t)):
            cases.add((tuple(sorted((x-y for x,y in zip(p,t)),reverse=True)),(12,15)))

# Every core has >=10 in its largest layer. In affine dimension <=2 a cap
# has at most four points (verified below), so multiplicity <=2 is too small.
def capreps(d):
    pts = list(product(range(3),repeat=d))
    ix = {v:i for i,v in enumerate(pts)}
    n = len(pts)
    negsum = [[ix[tuple((-x-y)%3 for x,y in zip(v,w))] for w in pts] for v in pts]
    frame = (0,) + tuple(3**i for i in range(d))
    raw = set()
    def gen(s, extra):
        raw.add(tuple(sorted(s)))
        for j,x in enumerate(extra):
            gen(s+(x,),[y for y in extra[j+1:] if all(negsum[x][v]!=y for v in s)])
    gen(frame,[x for x in range(n) if x not in frame and
               all(negsum[u][v]!=x for u,v in combinations(frame,2))])
    reps = []
    while raw:
        s = min(raw,key=lambda t:(len(t),t))
        reps.append(s)
        for f in permutations(s,d+1):
            o = np.array(pts[f[0]])
            mat = (np.array([pts[x] for x in f[1:]])-o)%3
            # Map standard little-endian frame to f; invert by table lookup.
            image = ((np.array(pts)[:,::-1]@mat + o)%3) @ (3**np.arange(d-1,-1,-1))
            if len(set(image.tolist()))!=n:
                continue
            inv = np.argsort(image)
            raw.discard(tuple(sorted(int(inv[x]) for x in s)))
    return reps

caps2, caps = capreps(2), capreps(3)
print("max planar cap",max(map(len,caps2)),"rank-three cap orbits",sorted(Counter(map(len,caps)).items()))
assert max(map(len,caps2))==4 and min(p[0] for p,T in cases)>=10
pts = list(product(range(3),repeat=3))
ix = {v:i for i,v in enumerate(pts)}
perm = np.array([[ix[tuple((x-y)%3 for x,y in zip(v,g))] for v in pts] for g in pts])
# Track exact unrestricted attainable sums by length, not indexed counts.
@lru_cache(None)
def saturated(a):
    spec = Counter()
    for s in caps:
        if not len(s)<=a<=2*len(s):
            continue
        for dup in combinations(s,a-len(s)):
            dp = np.zeros((a+1,27),dtype=bool)
            dp[0,0]=True
            for j,g in enumerate(s+dup):
                dp[1:j+2] |= dp[:j+1,perm[g]]
            full = tuple(np.nonzero(dp.all(axis=1))[0].tolist())
            zeros = tuple(np.nonzero(dp[:,0])[0].tolist())
            spec[full,zeros] += 1
    return spec

@lru_cache(None)
def qlayers(n):
    ans = []
    for u in range(n+1):
        for v in range(n-u+1):
            w=n-u-v
            sums=[set() for _ in range(n+1)]
            for i,j,k in product(range(u+1),range(v+1),range(w+1)):
                sums[i+j+k].add((j+2*k)%3)
            ans.append(tuple(frozenset(s) for s in sums))
    return list(set(ans))

@lru_cache(None)
def quotient_options(b,c):
    opts = set()
    for B,C in product(qlayers(b),qlayers(c)):
        good = tuple(sorted({j+k for j in range(b+1) for k in range(c+1)
                             if (j-k)%3==0 and any((-x)%3 in C[k] for x in B[j])}))
        opts.add(good)
    return opts

print("core cases",len(cases))
for (a,b,c),T in sorted(cases,reverse=True):
    # For rank three normalize A into H={x4=0}; if a required slice of A
    # covers H, it absorbs the entire horizontal carry of any quotient choice.
    sig=saturated(a)
    fail=checks=0
    for (full,zeros),m in sig.items():
        if any(t in zeros for t in T):
            continue
        for opts in quotient_options(b,c):
            checks+=m
            if not any(t-i in opts for t in T for i in full):
                fail+=m
    print((a,b,c),T,"rank3 A templates",sum(sig.values()),
          "nontrivial template/quotient checks",checks,"not yet excluded",fail)
```
