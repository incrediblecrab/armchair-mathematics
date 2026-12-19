```python
from collections import Counter
from itertools import product
from math import comb

m = 2
n = 4*m
P = list(product(range(2*m), repeat=2))  # shifts by 2m only swap the two points

def block(i, a, s):
    states = set()
    for q, r in product(range(m+1), repeat=2):
        k = q+r
        H = comb(q, 2) + comb(r, 2)
        for t in range(H, k*(m-1)-H+1):
            states.add((k, (i*m*k+t) % n, (a*k+s*t+2*m*q) % n))
    return states

def join(A, B):
    out = [set() for _ in range(n+1)]
    for k, x, y in A:
        for j, u, v in B:
            out[k+j].add(((x+u) % n, (y+v) % n))
    return out

def hit(L, R, length, target_y):
    return any(((-x) % n, (target_y-y) % n) in R[length-k]
               for k in range(length+1) for x, y in L[k])

B = [{p: block(i, *p) for p in ([(0, 0)] if i == 0 else P)} for i in range(4)]
left = {p: join(B[0][0, 0], B[1][p]) for p in P}
right = {(p, u): join(B[2][p], B[3][u]) for p, u in product(P, repeat=2)}
allowed = set(range(1, 2*m))
forbidden_hist = Counter()
core_free = []
candidates = []
for p1, p2, p3 in product(P, repeat=3):
    L, R = left[p1], right[p2, p3]
    if hit(L, R, n, 0):
        continue
    params = ((0, 0), p1, p2, p3)
    core_free.append(params)
    forbidden = tuple(c for c in range(n) if hit(L, R, n-1, -c))
    forbidden_hist[forbidden] += 1
    candidates.extend((params, c) for c in sorted(allowed.difference(forbidden)))

print("n, distinct cores, cores without an e=0 witness:", n, len(P)**3, len(core_free))
print("forbidden c residues -> number of surviving cores:", dict(forbidden_hist))
print("first 16 surviving cores, as (a_i,s_i) pairs:", core_free[:16])
print("number of counterexamples, first candidate:", len(candidates), candidates[:1])
```
