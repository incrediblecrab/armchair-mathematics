```python
from collections import Counter
from itertools import combinations
from math import gcd

# With slack 2, at least five distinct windows are needed. If T is
# covered by two adjacent pairs, T-T lies in three length-three arcs.
# For m=ord(d) >= 5 this forces m <= 9 and gcd(n,d) <= 2.
# The exceptional nonsplit placement with two singleton runs and three
# nonadjacent shifts requires n=6, already in this finite range.
orders = range(5, 10)
moduli = sorted({h*m for m in orders for h in (1, 2)})
print("Reduced moduli:", moduli)

def rot(x, t, n):
    t %= n
    return ((x << t) & ((1 << n)-1)) | (x >> (n-t))

def pts(x):
    return tuple(i for i in range(x.bit_length()) if x >> i & 1)

def normalized_C(n):
    for c in range(3, n):
        yield 1, (1 << c)-1
        for a in range(1, c//2+1):
            for g in range(1, (n-c)//2+1):
                yield 2, (1 << a)-1 | (((1 << (c-a))-1) << (a+g))

def ie(W):
    terms = [0]*len(W)
    for k in range(1, len(W)+1):
        for chosen in combinations(W, k):
            inter = chosen[0]
            for w in chosen[1:]:
                inter &= w
            terms[k-1] += 1 << inter.bit_count()
    return terms, sum(terms[::2])-sum(terms[1::2])

totals = Counter()
for n in moduli:
    for components, C in normalized_C(n):
        copies_C = [rot(C, j, n) for j in range(n)]
        shapes = set()
        for x, y in combinations(pts(C), 2):
            D = C ^ (1 << x) ^ (1 << y)
            if (D & ~rot(D, 1, n)).bit_count() <= 2:
                shapes.add(min(rot(D, j, n) for j in range(n)))
        for D in sorted(shapes):
            copies_D = [rot(D, j, n) for j in range(n)]
            T = {j for j, w in enumerate(copies_D) if w & ~C == 0}
            diff = {(u-v) % n for u in T for v in T}
            for d in range(1, n//2+1):
                if n//gcd(d, n) < 5 or any(k*d % n not in diff for k in range(7)):
                    continue
                W = tuple(dict.fromkeys(copies_D[k*d % n] for k in range(7)))
                if len(W) < 5:
                    continue
                assert all(any((u | v) & ~c == 0 for c in copies_C)
                           for i, u in enumerate(W) for v in W[i:])
                _, N = ie(W)
                benchmark = 1 << C.bit_count()
                totals[components, len(W), N, benchmark] += 1
                print("C runs, n, C, D, d, distinct, N, benchmark:",
                      components, n, pts(C), pts(D), d, len(W), N, benchmark)
print("Totals (C runs, distinct, N, benchmark):", sorted(totals.items()))

n, C, D, d = 7, 0b1011, 1, 1
W = [rot(D, i*d, n) for i in range(7)]
witness = [next(j for j in range(n) if (W[0] | w) & ~rot(C, j, n) == 0) for w in W]
assert all((W[i] | W[j]) & ~rot(C, i*d+witness[j-i], n) == 0
           for i in range(7) for j in range(i, 7))
print("Seed: C, D, d, witnesses for k=0..6, IE terms and N:",
      pts(C), pts(D), d, witness, ie(W))
```
