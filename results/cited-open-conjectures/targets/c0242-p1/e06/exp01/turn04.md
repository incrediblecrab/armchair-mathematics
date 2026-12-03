```python
from itertools import product
from math import comb

n, p, t = 8200, 4111, 4089
# The completed sieve at 4127 forced H[0:4074] = 0.
def blocks(indices):
    w = [((-1)**k * comb(t, k) % p, (t-2*k)**2 % p) for k in indices]
    for h in product(range(3), repeat=len(w)):
        yield (sum(v*b for v,(b,x) in zip(h,w)) % p,
               sum(v*b*x for v,(b,x) in zip(h,w)) % p), h

table = {}
for key, h in blocks(range(4074,4082)):
    table.setdefault(key, []).append(h)
rows = [a+b for (u,v),b in blocks(range(4082,4090))
        for a in table.get((-u % p,-v % p), ())]
assert len(rows) == 2

# H[4099]=H[0]=0 and F[4100]=0. Test all remaining trits
# directly, without using the previous run's exact center lookup.
weights = [(-1)**k * comb(n,k) for k in range(4074,4099)]
moduli = (65521, 1000003, 1000000007)
for row in rows:
    nz = [(4074+i,v) for i,v in enumerate(row) if v]
    prefix = sum(v*b for v,b in zip(row,weights))
    print("Nonzero prefix entries (k,H[k]):", nz)
    print("Prefix zeroth-moment residues:", [prefix % m for m in moduli])
    counts = [0]*len(moduli)
    exact0 = exact02 = 0
    for tail in product(range(3), repeat=9):
        moment = prefix + sum(v*b for v,b in zip(tail,weights[16:]))
        for i,m in enumerate(moduli):
            counts[i] += (moment % m == 0)
        if moment == 0:
            exact0 += 1
            moment2 = sum(v*b*(n-2*k)**2
                          for k,(v,b) in enumerate(zip(row+tail,weights),4074))
            if moment2 == 0:
                exact02 += 1
                print("Exact even survivor: prefix", nz, "tail", tail)
    print("Of 19683 tails, zeroth-moment passes modulo", moduli, ":", counts,
          "; exact m0 passes:", exact0, "; exact m0,m2 passes:", exact02)
```
