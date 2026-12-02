```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd
from shutil import which

p = 37
divs = [q for q in range(1, p) if 36 % q == 0]
K = [[0] * p for _ in range(p)]
for x in range(1, p):
    for y in range(1, p):
        K[x][y] = min(q * ((x + q - 1)//q + (y + q - 1)//q - 1) for q in divs)
assert all(K[x][1] == x for x in range(1, p))

def budgets(r, lo, available, prefix=()):
    if r == 0:
        yield prefix
        return
    for d in range(lo, available//r + 1):
        yield from budgets(r-1, d, available-d, prefix+(d,))

@cache
def shapes(n, b, hi):
    if n == 0:
        return ((),)
    if not b:
        return ()
    return tuple((a,)+t for a in range((n+b-1)//b, min(n, hi)+1)
                 for t in shapes(n-a, b-1, a))

# Exact generating functions packed in base 2^256. Even the product of
# 12 unrestricted local generating functions has coefficients below this base.
W = 256
@cache
def local(k, r, E, d):
    b = min(k, d-k+1)
    cap = min(37-k-r+1, 36-d-k, E+(r-2)*b)
    if d == k:
        cap = min(cap, gcd(k-1, 36))
    counts = [0] * (max(cap, 0)+1)
    for n in range(1, cap+1):
        counts[n] = sum(sum(max(0, a-r+2) for a in h) <= E
                        for h in shapes(n, b, n))
    return sum(c << (W*n) for n, c in enumerate(counts))

print("compiler for subsequent enumeration:", which("g++") or which("clang++"))
print("Workload BEFORE full pair-profile test; budgets unordered, profile slots labelled at equal d.")
print("k r | budgets | budgets after single-source profile test | joint assignments before pair tests")
for k in range(3, 9):
    N = p-k
    mask = (1 << (W*(N+1))) - 1
    for r in range(3, 36//k+1):
        nb = possible = workload = 0
        for D in budgets(r, k, 36):
            nb += 1
            E = 36-sum(D)
            prod = 1
            for d in D:
                prod = (prod * local(k, r, E, d)) & mask
                if not prod:
                    break
            c = prod >> (W*N)
            possible += bool(c)
            workload += c
        print(k, r, nb, possible, workload, flush=True)

# First actual r=3 test: balanced single-occupancy sections, with height
# lists taken from cyclic intervals in the smallest sufficiently large subgroup.
# Use the same normalized ray vectors for all three pairs, not independent
# discounts. Print the best actual external count even if it misses the budget.
g = next(a for a in range(2, p) if len({pow(a, j, p) for j in range(36)}) == 36)
V = ((1, 0), (0, 1), (-1, -1))
def direction(x, y):
    x %= p
    y %= p
    assert x or y
    return y*pow(x, -1, p) % p if x else p
rays = {direction(*v) for v in V}
for k in range(3, 9):
    N = p-k
    ns = tuple((N+i)//3 for i in range(3))
    q = next(q for q in divs if q >= max(ns))
    step = 36//q
    lists = [[tuple(pow(g, (shift+step*j) % 36, p) for j in range(n))
              for shift in range(36)] for n in ns]
    def pair(i, si, j, sj):
        vx, vy = V[i]
        wx, wy = V[j]
        return {direction(b*wx-a*vx, b*wy-a*vy)
                for a in lists[i][si] for b in lists[j][sj]}
    # Common multiplicative scaling does not change any projected direction;
    # each pair mask therefore depends only on the relative shift.
    pairs = {(i,j): [pair(i,0,j,t) for t in range(36)] for i,j in combinations(range(3),2)}
    best = min((len((pairs[0,1][u] | pairs[0,2][v] | pairs[1,2][(v-u)%36])-rays), u, v)
               for u in range(36) for v in range(36))
    D = tuple(k + (n > gcd(k-1,36)) for n in ns)
    E = 36-sum(D)
    kn = max(K[a][b]-1 for a,b in combinations(ns,2))
    print("r3 single-height-occupancy model:", dict(k=k,n=ns,d=D,E=E,
          Kneser=kn,actual_external=best[0],generator=g,step=step,shifts=(0,*best[1:]),
          passes=best[0]<=E), flush=True)
```
