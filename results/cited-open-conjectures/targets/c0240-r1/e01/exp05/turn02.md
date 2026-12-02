```python
from fractions import Fraction
from itertools import combinations
from math import comb
from collections import Counter

# Find the actual largest attainable N/2^d, separately for r<w and r=w.
# Both classes attain 19/32 or better with B a singleton:
# (n,w,r,d)=(6,3,2,5) and (5,2,2,4), respectively.
floor_ratio = Fraction(19, 32)
assert 2*(1 + (6*64)**6) < 2**64 and 65**6 < 2*64**6
assert (12*64)**3 < 2**64 and 65**3 < 2*64**3
# Thus the two large-d bounds from turn 1 are < 1/2 for all d>=64.
# They apply to r=w as well.

def size(n,w,r):
    return 1 + n*sum(comb(w-1,j) for j in range(r))

def parts(m,k):
    for cuts in combinations(range(1,m), k-1):
        a = (0,) + cuts + (m,)
        yield tuple(y-x for x,y in zip(a,a[1:]))

def complements(n,d):
    if n == d:
        yield frozenset(range(n))
        return
    for k in range(1,min(3,d,n-d)+1):
        for runs in parts(d,k):
            for gaps in parts(n-d,k):
                code = tuple(zip(runs,gaps))
                if any(code[i:]+code[:i] < code for i in range(1,k)):
                    continue
                D = set()
                pos = 0
                for run,gap in code:
                    D.update(range(pos,pos+run))
                    pos += run+gap
                yield frozenset(D)

def verify(n,w,r,D):
    shapes = [(0,)+s for s in combinations(range(1,w),r-1)]
    placements = []
    for P in shapes:
        T = [x for x in D if all((x+p)%n in D for p in P)]
        if len(T)*(len(T)-1)+1 < n:
            return None
        placements.append(T)
    hist = Counter()
    for i,T in enumerate(placements):
        for U in placements[:i+1]:
            c = len({(u-t)%n for t in T for u in U})
            if c != n:
                return None
            hist[c] += 1
    return dict(hist)

candidates = {True: [], False: []}
for d in range(4,64):
    for r in range(2,d//2+1):
        # Contiguous r-shape bound, expanded for k surviving runs.
        upper = max(2*k*d-2*k*k*r+k*k-k+1
                    for k in range(1,4) if k*r <= d)
        for n in range(max(d,2*r),upper+1):
            if 32*size(n,n//2,r) < 19*(1<<d):
                continue
            for w in range(r,n//2+1):
                N = size(n,w,r)
                ratio = Fraction(N,1<<d)
                if ratio >= floor_ratio:
                    candidates[r<w].append((ratio,n,w,r,d,N))

for interior,rows in candidates.items():
    rows.sort(reverse=True)
    label = "r<w" if interior else "r=w"
    print(label, "tuples >= 19/32 after necessary bounds:", len(rows),
          "relaxed maximum:", rows[0], flush=True)
    tested = 0
    for idx,(ratio,n,w,r,d,N) in enumerate(rows):
        for D in complements(n,d):
            tested += 1
            hist = verify(n,w,r,D)
            if hist is None:
                continue
            # Independently certify the winning example from the original definition.
            G = frozenset(range(n))
            B = G-D
            translates = [frozenset((b+x)%n for b in B) for x in G]
            omissions = {frozenset((x+p)%n for p in s)
                         for x in G for j in range(r+1)
                         for s in combinations(range(w),j)}
            F = [G-A for A in omissions]
            direct = Counter(sum(C <= (S & V) for C in translates)
                             for i,S in enumerate(F) for V in F[:i+1])
            assert len(F) == N and 0 not in direct and sum(direct.values()) == N*(N+1)//2
            print(label, "exact maximum:", ratio, "(n,w,r,d,N):", (n,w,r,d,N),
                  "D:", sorted(D), "B:", sorted(B),
                  "shape difference cardinalities:", hist,
                  "unordered member pairs by number of successful shifts:", sorted(direct.items()),
                  "earlier tuples fully rejected:", idx, "D tested:", tested, flush=True)
            break
        else:
            continue
        break
    else:
        raise AssertionError("singleton-B baseline missing")
```
