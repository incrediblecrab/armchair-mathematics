```python
from itertools import combinations
from collections import Counter

R = 496
edges = list(combinations(range(4, 9), 2))
V = [tuple(i for i in range(10) if m >> i & 1) for m in range(1024)]

def add(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i,a in enumerate(A)) + (m,)

def seed(a,b,c):
    A = tuple(15 ^ (1 << i) for i in range(4))
    for i,mark in enumerate([4]*a + [8]*b + [12]*(5-a-b), 4):
        m = mark
        for k,(u,v) in enumerate(edges):
            if v == i and c >> k & 1:
                m |= 1 << u
        A = add(A,m)
    return A

def has_p6(A):
    def dfs(x,avail,length):
        nxt = avail & A[x]
        if length == 5:
            return bool(nxt)
        rem = avail & ~A[x]
        for y in V[nxt]:
            if dfs(y,rem,length+1):
                return True
        return False
    f = (1 << len(A))-1
    return any(dfs(i,f ^ (1<<i),1) for i in range(len(A)))

def viable(A,L,H,full):
    N = tuple(a | (1 << x) for x,a in enumerate(A))
    assert ((1<<len(A))-1) & ~(N[0] | N[1]) == R
    W = tuple(R & ~n for n in N)
    if full:
        while True:
            # F[x] consists of robber vertices with a reply in W[x].
            F = tuple(sum(1<<r for r in range(4,9) if N[r]&w) for w in W)
            B = []
            for x,n in enumerate(N):
                b = W[x]
                for y in V[n]:
                    b &= F[y]
                B.append(b)
            B = tuple(B)
            if B == W:
                break
            W = B
    ok = 0
    for r in (*V[L|H], *range(9,len(A))):
        initial = 15 ^ (A[r]&15)
        if all(not (N[y]&initial) or (N[r]&wy) for y,wy in enumerate(W)):
            ok |= 1 << r
    # Residual winners must have a winning neighbor in the opposite cell.
    l = sum(1<<r for r in V[L&ok] if A[r]&H&ok)
    h = sum(1<<r for r in V[H&ok] if A[r]&L&ok)
    if not (l and h):
        return False
    return len(A)==9 or bool(ok&512 and A[9]&l and A[9]&h)

def incomparable_cover(F):
    cover = 0
    for s,t in combinations(F,2):
        if (s & ~t) and (t & ~s):
            cover |= s & t
    return cover

print("Independent labeled audit, all 1024 edge codes per row, no paw or mask assumptions.")
print("For each parking depth: viable bases, bases with feasible singlet, feasible singlets,"
      " bases with incomparable singlets through some private vertex of each residual color.")
for a,b in [(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)]:
    L = ((1<<a)-1)<<4
    H = ((1<<b)-1)<<(4+a)
    counts = Counter()
    for c in range(1024):
        A = seed(a,b,c)
        if has_p6(A):
            continue
        counts["P6-free"] += 1
        modes = [full for full in (False,True) if viable(A,L,H,full)]
        if not modes:
            continue
        families = {full:[] for full in modes}
        for t in range(0,512,16):
            if not (t&L and t&H):
                continue
            B = add(A,1|t)
            if has_p6(B):
                continue
            for full in modes:
                if viable(B,L,H,full):
                    families[full].append(t)
        for full,F in families.items():
            counts[full,"base"] += 1
            counts[full,"nonempty"] += bool(F)
            counts[full,"singlets"] += len(F)
            # If r wins when its residual mark is omitted, switching to omit
            # 0 or 1 requires winning replies x0 and x1, both adjacent to r.
            # Their R-neighborhoods s,t belong to the same family F by the
            # 0/1 symmetry. If s is contained in t, from x0 send mark 1 to
            # x1 and the other marks to 0,1. This covers all replies of x0.
            # The reverse inclusion works with x0 and x1 exchanged.
            cover = incomparable_cover(F)
            counts[full,"incomparable"] += bool(cover&L and cover&H)
    print((a,b,5-a-b),counts["P6-free"],
          {label:tuple(counts[full,k] for k in ("base","nonempty","singlets","incomparable"))
           for full,label in [(False,"immediate only"),(True,"fixed point")]},flush=True)
```
