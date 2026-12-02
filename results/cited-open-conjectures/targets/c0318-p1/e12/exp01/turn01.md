```python
from functools import cache, lru_cache
from math import comb, factorial
from time import monotonic
from collections import Counter

edges = [(a, b) for a in range(10) for b in range(a + 2, 10)]
bit = {e: 1 << i for i, e in enumerate(edges)}

@cache
def tri(a, b):
    if b - a <= 1:
        return (0,)
    return tuple(x | y | bit.get((a, k), 0) | bit.get((k, b), 0)
                 for k in range(a + 1, b)
                 for x in tri(a, k) for y in tri(k, b))

raw = tri(0, 10)
assert len(raw) == len(set(raw)) == 4862 and 0 in raw
M = sorted(set(raw) - {0}, key=lambda m: (m.bit_count(), m))
N = len(M)
R = [9 - m.bit_count() for m in M]
U = (1 << N) - 1
def ids(p):
    while p:
        z = p & -p
        yield z.bit_length() - 1
        p ^= z

S = [sum(1 << i for i, m in enumerate(M) if m & (1 << j))
     for j in range(len(edges))]
L = [sum(1 << i for i, r in enumerate(R) if r == k) for k in range(9)]
allowed = [sum(L[:k+1]) for k in range(9)]
adj = []
for m in M:
    p = 0
    for j in ids(m):
        p |= S[j]
    adj.append(p)

def W(q, r):
    return (r+1)*factorial(2*q+r-2)//(factorial(q-1)*factorial(q+r))
def cat(k):
    return comb(2*k, k)//(k+1)
star_hist = [(S[0] & l).bit_count() for l in L]
for q in range(6, 16):
    assert sum(c*W(q,r) for r,c in enumerate(star_hist)) == cat(q+7)
    assert sum(l.bit_count()*W(q,r) for r,l in enumerate(L)) + W(q,9) == cat(q+8)
print("r=0..8: all nonempty", [p.bit_count() for p in L],
      "ear (0,2)", star_hist, flush=True)

# Twice the positive common scale (q-1)!(q+9)!/(2q-1)!;
# t=q-6. Store the nine integer coefficients in separate 64-bit lanes.
def poly(r):
    a = [2*(r+1)]
    for h,k in ([(12+j,2) for j in range(r-1)] +
                [(6+j,1) for j in range(r+1,10)]):
        a = [h*x+k*y for x,y in zip(a+[0],[0]+a)]
    assert len(a) == 9
    return a
rows = [[0]*9] + [poly(r) for r in range(1,9)]
B, H = 1 << 64, 1 << 63
guard = sum(H << (64*i) for i in range(9))
assert all(sum(l.bit_count()*row[j] for l,row in zip(L,rows)) < H
           for j in range(9))
def pack(a):
    return sum(x << (64*j) for j,x in enumerate(a))
binom = [[comb(i,j) if j<=i else 0 for i in range(9)] for j in range(9)]

@lru_cache(32768)
def finite_ok(d):
    x = guard + d
    if x & guard == guard:
        return True
    a = [((x >> (64*j)) & (B-1))-H for j in range(9)]
    if next((v for v in reversed(a) if v),0) < 0:
        return False
    # Test every integer before the shift where all coefficients are nonnegative.
    while min(a) < 0:
        if a[0] < 0:
            return False
        a = [sum(v*b for v,b in zip(a,row)) for row in binom]
    return True

class Witness(Exception):
    pass
class Deadline(Exception):
    pass

start = monotonic()
def search(finite):
    w = list(map(pack,rows)) if finite else [(r+1)*(1<<r) for r in range(9)]
    target = sum(c*x for c,x in zip(star_hist,w))
    ok = finite_ok if finite else lambda d: d >= 0
    if not finite:
        assert target == 65536
    def weight(p):
        return sum((p & L[r]).bit_count()*w[r] for r in range(1,9))
    stats = Counter()
    deepest = 0
    def visit(p, budget, path):
        nonlocal deepest
        stats["nodes"] += 1
        deepest = max(deepest,len(path))
        if stats["nodes"] % 256 == 1 and monotonic()-start > 265:
            raise Deadline
        if ok(budget-weight(p)):
            stats["total_bounds"] += 1
            return
        # The largest candidate chord star is already a clique. Anchor one
        # color at each of its vertices, then fill those colors for free.
        # Star choice is heuristic only: use cardinality, not a floating weight.
        s = max(S, key=lambda a: (a & p).bit_count()) & p
        free = budget-weight(s)
        if not ok(free):
            raise Witness(path+tuple(ids(s)))
        rem = p ^ s
        for i in ids(s):
            if not rem:
                break
            pool = rem & allowed[R[i]] & ~adj[i]
            while pool:
                z = pool & -pool
                rem ^= z
                pool = (pool ^ z) & ~adj[z.bit_length()-1]
        # More colors, each charged at the largest r in it. Vertices are
        # ordered by decreasing r. The covered core cannot beat the budget.
        while rem:
            i = (rem & -rem).bit_length()-1
            if not ok(free-w[R[i]]):
                break
            free -= w[R[i]]
            pool = rem
            while pool:
                z = pool & -pool
                rem ^= z
                pool = (pool ^ z) & ~adj[z.bit_length()-1]
        if not rem:
            stats["color_bounds"] += 1
            return
        # Every improving extension uses a first vertex outside the core.
        for i in ids(rem):
            p ^= 1 << i
            visit(p & adj[i], budget-w[R[i]], path+(i,))
    mode = "all finite integer q>=6" if finite else "limit"
    try:
        visit(U,target,())
    except Deadline:
        print("INCOMPLETE",mode,dict(stats),"depth",deepest,flush=True)
        return False
    except Witness as e:
        clique = [M[i] for i in e.args[0]]
        assert len(set(clique)) == len(clique)
        assert all(m & n for i,m in enumerate(clique) for n in clique[:i])
        hist = Counter(9-m.bit_count() for m in clique)
        lim = sum(c*(r+1)*(1<<r) for r,c in hist.items())
        q = 6
        def value(q):
            return sum(c*W(q,r) for r,c in hist.items())
        while value(q) <= cat(q+7):
            q = q+1 if finite else 2*q
        print("WITNESS",mode,"n",q+10,"limit",lim,"r counts",sorted(hist.items()),
              "exact size",value(q),"ear",cat(q+7),"disjoint pairs",0,
              "masks lexicographic endpoint bits",list(map(hex,clique)),flush=True)
        return False
    print("CERTIFIED",mode,dict(stats),"depth",deepest,
          "maximum",([sum(c*row[j] for c,row in zip(star_hist,rows))
                      for j in range(9)] if finite else target),flush=True)
    return True

if search(False):
    search(True)
```
