```python
from functools import cache
from itertools import combinations
from collections import Counter

w = (25, 2, -21, 28, 5, -18)
x = (5, -15, -16, 28, 25, -6)
M = max(w)
pairs = tuple(combinations(range(6), 2))

@cache
def length(v):
    return sum(abs((v[j] - v[i]) // 6) for i, j in pairs)

def block_mask(v):
    return int(v[0] > v[1] > v[2]) + 2 * int(v[3] > v[4] > v[5])

def heads(v, p):
    return tuple(c if i < p else c - 6 for i, c in enumerate(v))

def rank(h, q):
    return sum(max(0, 1 + (a - q) // 6) for a in h)

# Proposition 6.2: p=1,...,6 suffice by simultaneous periodicity.
# For q below all heads, two ranks agree: the heads have the same
# sum and each residue occurs once. Above all heads both ranks vanish.
wh = tuple(heads(w, p) for p in range(1, 7))
@cache
def top_rank(p, q):
    return rank(wh[p-1], q)

@cache
def below_top(v):
    if max(v) > M:
        return False
    for p, h in enumerate(wh, 1):
        g = heads(v, p)
        for q in range(max(max(g), max(h)), min(min(g), min(h)) - 1, -1):
            if rank(g, q) > top_rank(p, q):
                return False
    return True

def neighbors(v):
    # Enumerate left reflections directly on VALUES, without reduced words.
    # Any product <= w has maximum entry <= M by r_w(6,M+1)=0.
    # If two entries become A+D and B-D this bounds D on both sides.
    for i, j in pairs:
        A, B = v[i], v[j]
        lo, hi = B - M, M - A
        for D in range(lo + (B - A - lo) % 6, hi + 1, 6):
            u = list(v)
            u[i], u[j] = A + D, B - D
            u = tuple(u)
            if below_top(u):
                low, span = (A, D) if D > 0 else (B, -D)
                a = 1 + (low - 1) % 6
                yield (a, a + span), u

assert below_top(x) and block_mask(x) == block_mask(w) == 3
L = length(w)
seen, frontier, degrees, profile = {x}, {x}, {}, Counter()
while frontier:
    following = set()
    for v in frontier:
        adj = list(neighbors(v))
        assert len(adj) == len({u for _, u in adj})
        assert sum(length(u) < length(v) for _, u in adj) == length(v)
        degrees[v] = len(adj)
        profile[length(v) - length(x), len(adj) - L] += 1
        following.update(u for _, u in adj if length(u) == length(v) + 1)
    frontier = following - seen
    seen.update(frontier)

assert w in seen
print("independent rank-count check:", "w", w, "length", L,
      "x", x, "length", length(x), "degree", degrees[x])
print("all upward neighbors of x: (left label t_{a,b}, window, length, degree, block mask)")
for label, u in sorted(neighbors(x)):
    if length(u) > length(x):
        print(label, u, length(u), degrees[u], block_mask(u))
print("whole [x,w]: counts by (height above x, defect)", sorted(profile.items()))
```
