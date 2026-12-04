```python
from itertools import combinations, product
from collections import Counter

# K4 with opposite edges 01 and 23 replaced by 0-4-5-1 and 2-6-7-3.
tile = [(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)]
cap = [(i,j) for i,j in combinations(range(8), 2)
       if (i ^ j).bit_count() == 1 and (i,j) != (0,1)]
L, R, C = (4,5), (6,7), (0,1)

def independent(edges):
    forbidden = [(1 << i) | (1 << j) for i,j in edges]
    return [s for s in range(256) if all(s & e != e for e in forbidden)]

def state(s, port):
    i,j = port
    return ((s >> i) & 1) + 2*((s >> j) & 1)

def swap(s):
    return ((s & 1) << 1) | ((s & 2) >> 1)

def profile(s):
    return (s & 15).bit_count(), (s >> 4).bit_count()

def frontier(P):
    return sorted((i,j) for i,j in P
                  if not any(x >= i and y >= j and (x,y) != (i,j) for x,y in P))

T, K = independent(tile), independent(cap)
alpha = max(s.bit_count() for s in T)
print("Tile profile multiplicities:", sorted(Counter(map(profile,T)).items()))
print("Tile alpha:", alpha)
# These local tests give an induction for arbitrary lengths, not just a sample.
for forbidden in (0,1,2):
    P = {profile(s) for s in T if not state(s,L) & forbidden}
    print("Incoming forbidden mask:", forbidden, "tile frontier:", frontier(P),
          "cap alpha:", max(s.bit_count() for s in K if not state(s,C) & forbidden))
assert all(state(s,R) != 3 for s in T)

# Find eight independent sets covering each tile vertex exactly three times.
rows = next(A for A in combinations([s for s in T if s.bit_count() == alpha], 8)
            if all(sum((s >> i) & 1 for s in A) == 3 for i in range(8)))
even = sum(1 << i for i in range(8) if i.bit_count() % 2 == 0)
caprows = (even,)*4 + (255 ^ even,)*4
assert set(caprows) <= set(K)
print("Equiprobable tile rows:", [tuple(i for i in range(8) if s >> i & 1) for s in rows])
print("Tile port counts (empty, first, second):",
      [[sum(state(s,p) == k for s in rows) for k in range(3)] for p in (L,R)])

# A permutation pairs equiprobable rows without an occupied matching edge.
from itertools import permutations
def join(A,p,B,q,twist):
    left = [swap(state(s,p)) if twist else state(s,p) for s in A]
    right = [state(s,q) for s in B]
    return next(perm for perm in permutations(range(8))
                if all(not (x & right[j]) for x,j in zip(left,perm)))

for name,A,p,B,q in [("tile-tile",rows,R,rows,L), ("cap-tile",caprows,C,rows,L),
                     ("tile-cap",rows,R,caprows,C)]:
    print(name, "row permutations for straight and crossed matches:",
          [join(A,p,B,q,twist) for twist in (False,True)])

# Independent maximum-weight calculation: retain the best weight per outgoing mask.
def mwis(t,a,b,c,capped):
    dp = {0:0}
    if capped:
        dp = {k:max(c*s.bit_count() for s in K if state(s,C) == k)
              for k in {state(s,C) for s in K}}
    for h in range(t):
        nxt = {}
        for s in T:
            x,y = profile(s)
            l,r = state(s,L),state(s,R)
            vals = [v for k,v in dp.items() if not (l & (swap(k) if h%2 else k))]
            if vals:
                w = max(vals) + a*x + b*y
                nxt[r] = max(nxt.get(r,w),w)
        dp = nxt
    if capped:
        return max(v+c*s.bit_count() for k,v in dp.items() for s in K if not k & state(s,C))
    return max(dp.values())

for t in (1,2,5,16):
    for capped in (False,True):
        for a,b,c in product(range(4), repeat=3):
            M = mwis(t,a,b,c,capped)
            W = 4*t*(a+b) + (16*c if capped else 0)
            D = 8*M - 3*W
            assert D == 4*t*abs(a-b) + (16*c if capped else 0), (t,capped,a,b,c,W,M,D)
        n = 8*t + 16*capped
        M = mwis(t,1,1,1,capped)
        print("Unit weights: t, capped, n, alpha, D =", t,capped,n,M,8*M-3*n)
```
