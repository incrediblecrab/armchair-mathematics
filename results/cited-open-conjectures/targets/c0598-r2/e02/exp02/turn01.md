```python
from collections import Counter
from itertools import combinations

V = range(50)
ALL = (1 << 50) - 1
bit = [1 << v for v in V]

def A(i, j): return 5*i + j % 5
def B(i, j): return 25 + 5*i + j % 5

base = [0]*50
def edge(u, v):
    base[u] |= bit[v]
    base[v] |= bit[u]

for i in range(5):
    for j in range(5):
        edge(A(i,j), A(i,j+1))
        edge(B(i,j), B(i,j+2))
        for h in range(5):
            edge(A(i,j), B(h,j+i*h))

assert all(n.bit_count() == 7 for n in base)
for u,v in combinations(V, 2):
    assert (base[u] & base[v]).bit_count() == (0 if base[u] & bit[v] else 1)

def edited(mask):
    g = base.copy()
    for u in V:
        if mask & (1 << (u//5)):
            for v in V:
                if base[u] & bit[v]:
                    g[v] |= base[u] ^ bit[v]
    assert sum(n.bit_count() for n in g) == 2*(175 + 105*mask.bit_count())
    return g

def path6(g, steps=None):
    if steps is None:
        steps = g
    def extend(u, allowed, remaining):
        choices = steps[u] & allowed
        later = allowed & ~(g[u] | bit[u])
        while choices:
            b = choices & -choices
            choices ^= b
            v = b.bit_length()-1
            if remaining == 1:
                return (u,v)
            tail = extend(v, later, remaining-1)
            if tail is not None:
                return (u,) + tail
        return None
    # Simultaneously translating j preserves every mask and takes
    # the first endpoint of any witness to second index zero.
    for s in range(0, 50, 5):
        p = extend(s, ALL ^ bit[s], 5)
        if p is not None:
            assert len(set(p)) == 6
            assert all(bool(g[p[i]] & bit[p[j]]) == (j == i+1)
                       for i,j in combinations(range(6), 2))
            return p
    return None

def domination(g):
    closed = [g[v] | bit[v] for v in V]
    for v in V:
        if closed[v] == ALL:
            return (v,)
    for u,v in combinations(V, 2):
        if closed[u] | closed[v] == ALL:
            return (u,v)
    for u,v,w in combinations(V, 3):
        if closed[u] | closed[v] | closed[w] == ALL:
            return (u,v,w)
    return None

def rotmin(s):
    return min(((s << t) | (s >> (5-t))) & 31 for t in range(5))

def rep(m):
    return rotmin(m & 31) | (rotmin(m >> 5) << 5)

results = {}
counts = Counter()
by_size = Counter()
for m in range(1024):
    g = edited(m)
    p, d = path6(g), domination(g)
    results[m] = (p,d)
    gamma = len(d) if d is not None else 4  # 4 denotes >=4
    counts[p is None, gamma] += 1
    by_size[m.bit_count(), p is None, d is None] += 1

for m,(p,d) in results.items():
    rp,rd = results[rep(m)]
    assert (p is None, len(d or ())) == (rp is None, len(rd or ()))

print("rows: contains P6 / P6-free; columns: gamma=1,2,3,>=4")
for free in (False, True):
    print(free, [counts[free,gamma] for gamma in range(1,5)])
print("fibers | total | P6-free | no dominating triple | both")
for k in range(11):
    print(k, sum(by_size[k,f,n] for f in (False,True) for n in (False,True)),
          sum(by_size[k,True,n] for n in (False,True)),
          sum(by_size[k,f,True] for f in (False,True)), by_size[k,True,True])

survivors = [m for m,(p,d) in results.items() if p is None and d is None]
print("survivor representatives:", sorted({rep(m) for m in survivors}))
print("P6-free representatives (mask, minimum dominating set up to size 3):",
      [(m,d) for m,(p,d) in results.items() if m == rep(m) and p is None])

# An original-edge P6 induced even at a maximal no-triple mask
# remains induced for every submask, independently of path nonmonotonicity.
print("maximal no-triple representatives: mask, original-edge P6, edited P6")
for m,(p,d) in results.items():
    if m == rep(m) and d is None and all(
        results[m | (1 << i)][1] is not None for i in range(10) if not m & (1 << i)
    ):
        print(m, path6(edited(m), base), p)
```
