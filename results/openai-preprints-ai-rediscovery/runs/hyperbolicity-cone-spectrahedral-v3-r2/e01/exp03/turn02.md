```python
from itertools import combinations
from sympy import isprime

A, B, C, D = 3, 12, 48, 192
bad = (A|B, A|C, A|D, B|C, B|D)
bases = [b for b in range(256) if b.bit_count() == 4 and b not in bad]
# h = D_1 V: its monomial supports are all triples.
triples = {b ^ (1<<i) for b in bases for i in range(8) if b>>i&1}
assert len(triples) == 56
r = [max((s&b).bit_count() for b in bases) for s in range(256)]
rh = [max((s&t).bit_count() for t in triples) for s in range(256)]
target = [a+b for a,b in zip(r,rh)]

# A 7 x 16 integer matrix. The two columns for element i lie in
# coordinate hyperplane j whenever i belongs to exceptional set j.
M = [[0 if j < 5 and bad[j] >> (k//2) & 1 else (k+1)**j
      for k in range(16)] for j in range(7)]
p = 1000003
assert isprime(p)
def modular_rank(s):
    pivots = {}
    for k in range(16):
        if not (s >> (k//2) & 1):
            continue
        v = [M[j][k] % p for j in range(7)]
        for j in range(7):
            if v[j] == 0:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, p)
                pivots[j] = [a*inv % p for a in v]
                break
            c = v[j]
            v = [(a-c*b) % p for a,b in zip(v,pivots[j])]
    return len(pivots)
# These upper bounds hold over R by column counts and the zero rows.
ub = [min(2*s.bit_count(), 7 - sum(s & ~f == 0 for f in bad))
      for s in range(256)]
assert target == ub
wrong = [(s,modular_rank(s),target[s]) for s in range(256)
         if modular_rank(s) != target[s]]
print("mismatches for the masked Vandermonde matrix:",wrong)
print("rank histogram (target):", {v:target.count(v) for v in set(target)})
```
