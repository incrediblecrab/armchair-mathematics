```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction

def forward(a, b):
    return (b - a) % 5 in (1, 2)

def words(prefix=(), left=(2, 2, 2, 2, 2)):
    if len(prefix) == 10:
        if prefix[-1] != prefix[0]:
            yield prefix
        return
    for a, n in enumerate(left):
        if n and (not prefix or a != prefix[-1]):
            yield from words(prefix + (a,), left[:a] + (n-1,) + left[a+1:])

H = [0] * 6
total = 0
for w in words():
    total += 1
    sign = 0
    first = {}
    h = 0
    for i, a in enumerate(w):
        if a in first:
            h += first[a] == sign
        else:
            first[a] = sign
        sign ^= not forward(a, w[(i+1) % 10])
    if sign == 0:
        H[h] += 2  # both initial signs; roots are already distinguished

A = [sum(comb(h, j)*H[h] for h in range(j, 6)) for j in range(6)]
print("rooted class words:", total, "even-flip words:", sum(H)//2)
print("H by same-sign class count:", H)
print("coefficients W_j(t) / t^(10-j):", A)

def arc(u, v):
    a, s = u[:2]
    b, z = v[:2]
    return a != b and forward(a, b) == (s == z)

# Independent count: choose two actual vertices per class, then count
# Hamilton cycles of that induced digraph rooted at one fixed vertex.
def subset_count(t):
    result = 0
    for p in product(range(max(0, 2-t), min(t, 2)+1), repeat=5):
        mult = prod(comb(t, n)*comb(t, 2-n) for n in p)
        V = [(a, s, i) for a, n in enumerate(p)
             for s, m in enumerate((n, 2-n)) for i in range(m)]
        adj = [[j for j in range(10) if arc(v, V[j])] for v in V]
        @cache
        def extend(i, unused):
            if not unused:
                return int(0 in adj[i])
            return sum(extend(j, unused ^ (1 << j))
                       for j in adj[i] if unused & (1 << j))
        result += mult * extend(0, 1022)
        extend.cache_clear()
    return result

for t in (1, 2, 3, 4):
    W = [a*t**(10-j) for j, a in enumerate(A)]
    rooted = sum((-1)**j*x for j, x in enumerate(W))
    assert rooted == sum(H[h]*t**(10-h)*(t-1)**h for h in range(6))
    assert rooted % 10 == 0
    cycles = rooted // 10
    if t <= 2:
        direct = subset_count(t)
        assert direct == cycles
        print("independent induced-subset count:", t, direct)
    print("t, W, C2, surviving fraction:", t, W, cycles, Fraction(rooted, W[0]))

# In the same family, try pairs of backward laps, plus one forward lap
# for odd k. Label the successive occurrences of each signed class distinctly.
def witness(k):
    walk = [(i % 5, i % 2) for i in ()]
    for i in range(10*(k//2)):
        walk.append((-i % 5, i % 2))
    if k % 2:
        walk.extend((a, 0) for a in range(5))
    used = {}
    cycle = []
    for v in walk:
        cycle.append((*v, used.get(v, 0)))
        used[v] = used.get(v, 0) + 1
    return cycle

for t in range(1, 11):
    for k in range(1, 2*t+1):
        C = witness(k)
        assert len(set(C)) == len(C) == 5*k
        assert all(i < t for _, _, i in C)
        assert all(sum(v[0] == a for v in C) == k for a in range(5))
        assert all(arc(v, C[(i+1) % len(C)]) for i, v in enumerate(C))
print("t=1, k=2 witness (class, sign bit, clone):", witness(2))
```
