```python
from math import comb
from functools import lru_cache

q, r = 9, 5
site = 2*q - 1
target = r*q
bits = r*site + 1
base = 1 << bits
mask = base - 1

@lru_cache(None)
def H(a, b):
    h = [0]*q
    for x in range(a+1):
        for y in range(b+1):
            h[(x-y) % q] += (comb(a,x)*comb(b,y)) << (bits*(x+y))
    return h

def matrix(g, h, j):
    return [[h[(-v-g*u) % q]*j[v] for v in range(q)] for u in range(q)]

def square(m):
    cols = list(zip(*m))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in m]

def trace_count(m4, twist):
    packed = sum(m4[u][v]*twist[v][u] for u in range(q) for v in range(q))
    return (packed >> (bits*target)) & mask

# Coefficients count indexed subsets of at most 85 terms, so base-2^86
# digits never carry. A closed path has its start fixed by the last edge.
gammas = [(1,t) for t in range(q)] + [(-2,2)]
results = {g: [] for g in gammas}
for a in range(site+1):
    for b in range(site-a+1):
        for c in range(site-a-b+1):
            d = site-a-b-c
            caps = (a,b,c,d)
            h, j = H(a,b), H(c,d)
            for ordinary, twists in [(1,range(q)), (-2,(2,))]:
                m4 = square(square(matrix(ordinary,h,j)))
                for t in twists:
                    n = trace_count(m4, matrix(t,h,j))
                    assert 0 <= n <= comb(85,45)
                    if caps == (17,0,0,0):
                        assert n == comb(17,9)**5
                    results[ordinary,t].append((n,caps))

for (g,t), rows in results.items():
    assert len(rows) == comb(20,3)
    zeros = [caps for n,caps in rows if n == 0]
    low = min(n for n,caps in rows)
    print("ordinary,twist", (g,t), "tested", len(rows), "zero", len(zeros),
          "min", low, "min_caps", min(caps for n,caps in rows if n == low),
          "min_ties", sum(n == low for n,caps in rows),
          "balanced(5,4,4,4)", next(n for n,caps in rows if caps == (5,4,4,4)),
          "zero_examples", zeros[:3])
```
