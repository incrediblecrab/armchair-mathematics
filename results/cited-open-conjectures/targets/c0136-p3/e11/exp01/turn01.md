```python
from collections import Counter
from functools import cache
from itertools import groupby
from math import comb, factorial, prod
from shutil import which

M = 5**60
inv2 = (M + 1) // 2

def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v

df = [prod(range(1, 2*d + 2, 2)) for d in range(70)]

def splits(groups, i=0, left=(), right=(), weight=0, mult=1):
    if i == len(groups):
        yield left, right, weight, mult
        return
    d, m = groups[i]
    for j in range(m + 1):
        yield from splits(groups, i+1, left+(d,)*j, right+(d,)*(m-j),
                          weight+j*(d-1), mult*comb(m, j))

@cache
def N(D):
    n = len(D)
    g, rem = divmod(sum(D) - n + 3, 3)
    assert not rem and g >= 0 and 2*g-2+n > 0
    if g == 0:
        return (factorial(n-3)*prod(df[d] for d in D)
                // prod(factorial(d) for d in D)) % M
    if n == 1:
        return df[D[0]] % M
    d, R = D[0], D[1:]
    if d == 1:
        return 3*(2*g-2+len(R))*N(R) % M
    groups = tuple((j, len(tuple(run))) for j, run in groupby(R))
    ans = pos = 0
    for j, count in groups:
        if j+d >= 1:
            child = tuple(sorted(R[:pos] + R[pos+1:] + (j+d-1,)))
            ans += count*(2*j+1)*N(child)
        pos += count
    if d == 0:
        return ans % M
    for a in range(d-1):
        b = d-2-a
        ans += 12*g*N(tuple(sorted(R+(a,b))))
    for L, H, w, mult in splits(groups):
        for a in range((-w-2) % 3, d-1, 3):
            b = d-2-a
            h = (a+2+w)//3
            if 0 <= h <= g and 2*h-1+len(L) > 0 and 2*(g-h)-1+len(H) > 0:
                ans += (inv2*mult*comb(g,h)*N(tuple(sorted(L+(a,))))
                        * N(tuple(sorted(H+(b,)))))
    return ans % M

def C(g, D):
    return 24**g * factorial(g) * prod(df[d] for d in D)

def parts(t, lo=1):
    if t == 0:
        yield ()
    for i in range(lo, t+1):
        for rest in parts(t-i, i):
            yield (i,)+rest

check = (2,2,4,8)
assert N(check)*33177600 % M == 27629*C(5,check) % M
check = (2,)*11 + (53,)
assert N(check) % 5**57 == 3550584124054408935889127234649658203125

lengths = tuple(range(10,66,5))
pop = [[0]*67 for _ in range(67)]
pop[0][0] = 1
for d in range(1,67):
    for t in range(d,67):
        for n in range(1,t+1):
            pop[t][n] += pop[t-d][n-1]
print("Target populations (not scanned counts):", {n:pop[66][n] for n in lengths})
print("Native compiler:", which("c++") or which("g++"), flush=True)

# Exact first slice: all tuples in which the largest shifted part is >= 48.
tested = Counter()
best = {}
witness = None
for t in range(19):
    for P in parts(t):
        D = tuple(x+1 for x in P) + (67-t,)
        c = C(23,D)
        k = v5(c)-11
        r = N(D)
        assert k <= 59
        if k > 0 and r % 5**k:
            print("EXCESS", D, "k", k, "N mod 5^k", r % 5**k, flush=True)
            raise SystemExit
        if r:
            e = v5(c)-v5(r)
            if e > best.get(len(D), -100):
                best[len(D)] = e
            if e == 11 and witness is None:
                unit = (r//5**k)*pow(c//5**(k+11), -1, 125) % 125
                witness = (D,k,r,unit)
                print("ATTAINMENT (D,k,N mod 5^60,5^11 I mod 125):", witness, flush=True)
        tested[len(D)] += 1
print("Slice scanned at target lengths:", {n:tested[n] for n in lengths})
print("Slice maxima (-v5(I)) by length:", dict(sorted(best.items())))
print("Total slice:", sum(tested.values()), "witness:", witness, "memo:", N.cache_info())
```
