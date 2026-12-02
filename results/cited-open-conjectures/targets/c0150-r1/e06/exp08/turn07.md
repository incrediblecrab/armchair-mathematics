```python
from functools import cache
from itertools import product
from math import prod

# In a minimum-weight coloring each vertex has color <= its degree:
# otherwise some smaller color is absent from its neighbors.
# Maximum degree in these four-bit tests is 16.
C = range(17)
root = tuple((h, 1) for h in C)
unit = tuple((0, 1) for h in C)

def best(row):
    m = min(x for x, _ in row)
    return m, sum(a for x, a in row if x == m)

def block(row):
    return tuple(best(row[:h] + row[h+1:]) for h in C)

def combine(x, y):
    return tuple((a+b, u*v) for (a, u), (b, v) in zip(x, y))

@cache
def B(t):
    x = root
    for u in t:
        x = combine(x, branch(u))
    return x

@cache
def branch(t):
    return block(B(t))

def count_at_lower_bound(term, weight):
    assert term[0] >= weight
    return term[1] if term[0] == weight else 0

def arm(w, t):
    for bit in reversed(w):
        t = ((), t) if bit == 0 else ((t,),)
    return t

pool = [(1, ())]
tips = {1: [()]}
def forests(n, start):
    if n == 0:
        yield ()
        return
    for i in range(start, len(pool)):
        m, t = pool[i]
        if m > n:
            break
        for f in forests(n-m, i):
            yield (t,) + f

for m in range(2, 10):
    tips[m] = list(forests(m-1, 0))
    pool.extend((m, t) for t in tips[m])

d = 4
k = 2**(d-1)
words = list(product((0, 1), repeat=d))
leaves = [unit]
for r in range(4):
    leaves.append(combine(leaves[-1], branch(())))

tot = [0]*12
print("m | tips, bare-bound, bare-leading, matched-leading, "
      "bouquet-leading(r=1..4), marked-pairs, marked-bound, marked-leading, bouquet-bound")
for m, ts in tips.items():
    stats = [0]*12
    previous = []
    for t in ts:
        stats[0] += 1
        mu, ways = best(B(t))
        # A[h] counts optimal tip colorings whose root avoids color h.
        A = [ways - (a if v == mu else 0) for v, a in B(t)[:2]]
        g = [unit, unit]
        for w in words:
            i = sum(w) % 2
            g[i] = combine(g[i], branch(arm(w, t)))
        e, o = (combine(root, v) for v in g)
        be, bo = best(e), best(o)
        lb = k*(d+mu)
        j = d % 2
        # At the lower bound every pair uses 0 and 1, and the hub is 0.
        # Each zero bit flips the incoming color; each one bit preserves it.
        assert (count_at_lower_bound(be, lb), count_at_lower_bound(bo, lb)) == (
            A[j]**k, A[1-j]**k)
        stats[1] += A[0] != A[1]
        stats[2] += be != bo
        stats[3] += best(combine(e, leaves[1])) != best(combine(o, leaves[1]))

        e_attached, o_attached = combine(e, block(o)), combine(o, block(e))
        for r in range(1, 5):
            x = best(combine(e_attached, leaves[r]))
            y = best(combine(o_attached, leaves[r]))
            # At 2*lb+1 the bouquet hub must have color 1, the other 0.
            assert (count_at_lower_bound(x, 2*lb+1), count_at_lower_bound(y, 2*lb+1)) == (
                A[1-j]**(2*k), A[j]**(2*k))
            stats[3+r] += x != y
        stats[11] += A[0] != A[1]

        for gu, eu, Au, muu in previous:
            x = best(combine(e, gu[1]))
            y = best(combine(eu, g[1]))
            bound = k*(2*d+mu+muu)
            c = (A[j]*Au[1-j])**k
            f = (Au[j]*A[1-j])**k
            assert (count_at_lower_bound(x, bound), count_at_lower_bound(y, bound)) == (c, f)
            stats[8] += 1
            stats[9] += c != f
            stats[10] += x != y
        previous.append((g, e, A, mu))
    print(m, stats)
    tot = [a+b for a, b in zip(tot, stats)]
print("total", tot)
```
