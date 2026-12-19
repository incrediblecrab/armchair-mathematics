```python
from functools import cache
from itertools import product
from math import factorial, prod

J = (1, 2, 3, 4, 6, 12)
mu = {1: 1, 2: -1, 3: -1, 4: 0, 6: 1, 12: 0}
types = (1, 2, 3, 4, 6, 12, -1, -2, -3, -6)

@cache
def cycles(a, j):
    m = abs(a)
    unseen = set(range(m))
    out = []
    while unseen:
        x = min(unseen)
        mask, sign = 0, 1
        while x in unseen:
            unseen.remove(x)
            mask |= 1 << x
            wraps, x = divmod(x + j, m)
            if a < 0 and wraps % 2:
                sign = -sign
        out.append((mask, sign))
    return tuple(out)

def masses(A):
    F = []
    for j in J:
        B = [b for a in A for b in cycles(a, j)]
        p = sum(s == 1 for mask, s in B)
        F.append(factorial(p) * prod(mask.bit_count() if s == 1 else 2
                                     for mask, s in B))
    return tuple(sum(mu[j//i]*v for i, v in zip(J,F) if j%i == 0) for j in J)

# Every order-12 signed cycle type consists of a witness below plus other
# blocks. Remove positive cycles, negative six-cycles, and packets of
# 4 negative singletons, 2 negative two-cycles, or 2 negative three-cycles.
witnesses = [(12,), (-6,)] + list(product((4,-2), (3,6,-3)))
packets = [(a,) for a in (1,2,3,4,6,12,-6)] + [(-1,)*4, (-2,)*2, (-3,)*2]
rows = []
for w in witnesses:
    vals = [masses(w + (-1,)*u + (-2,)*v + (-3,)*z)
            for u,v,z in product(range(4), range(2), range(2))]
    rows.extend(vals)
    print("witness", w, "16 residual cases, minima", tuple(map(min, zip(*vals))))
print("core count and minima:", len(rows), tuple(map(min, zip(*rows))))
print("packet count and minima:", len(packets), tuple(map(min, zip(*map(masses, packets)))))
assert min(map(min, rows)) >= 0 and all(min(masses(P)) >= 0 for P in packets)

# Check every single-block codeword restriction, without assuming that
# the global code splits. tau is k*L mod 2 on the original cycle.
# A principal filter has the form {j : s divides j}; intersections of
# these filters are principal, even for codewords coupling many blocks.
filters = {tuple(j for j in J if j % s == 0): s for s in J}
hist = dict.fromkeys(J, 0)
for a in types:
    for c, tau in product(range(1 << abs(a)), (0,1)):
        support = tuple(j for j in J if all(
            (c & mask in (0, mask)) if sign == 1 else (c & mask == tau*mask)
            for mask, sign in cycles(a,j)))
        assert support in filters, (a,c,tau,support)
        hist[filters[support]] += 1
print("single-block parity/word supports by least divisor:", hist, "total:", sum(hist.values()))
```
