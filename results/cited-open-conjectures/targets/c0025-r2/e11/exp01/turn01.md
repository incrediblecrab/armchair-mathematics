```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

import numpy as np
from sympy import Matrix

# Character lattice in the simple-root basis; roots 0 and 1 are long.
I = np.eye(4, dtype=np.int64)
C = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = []
for i in range(4):
    s = I.copy()
    s[i, :] -= C[:, i]
    S.append(s)

def key(a):
    return tuple(map(int, a.flat))

W = {key(I): I}
queue = deque([I])
while queue:
    a = queue.popleft()
    for s in S:
        b = a @ s
        if key(b) not in W:
            W[key(b)] = b
            queue.append(b)
assert len(W) == 1152
roots = np.array(sorted({tuple(w[:, i]) for w in W.values() for i in range(4)}))
assert len(roots) == 48

# F on characters for the field of size 2. For size 8 use 2F.
F = np.fliplr(I) @ np.diag([2, 2, 1, 1])
assert np.array_equal(F @ F, 2*I)
remaining = {key(w @ F) for w in W.values()}
types = []
while remaining:
    seed = min(remaining)
    a = np.array(seed).reshape(4, 4)
    remaining.remove(seed)
    queue = deque([a])
    size = 0
    while queue:
        b = queue.popleft()
        size += 1
        for s in S:
            c = s @ b @ s
            if key(c) in remaining:
                remaining.remove(key(c))
                queue.append(c)
    assert 1152 % size == 0
    types.append((a, 1152 // size))
assert len(types) == 11 and sum(Fraction(1,r) for _,r in types) == 1

def torus(a, scale):
    # T = Hom(X/(scale*a-I)X, Q/Z); enumerate using common denominator n.
    B = Matrix((scale*a-I).T.tolist())
    n = abs(int(B.det()))
    generators = np.array(B.adjugate().tolist(), dtype=np.int64).T
    zero = (0,0,0,0)
    pts = {zero}
    queue = deque([zero])
    while queue:
        p = queue.popleft()
        for v in generators:
            u = tuple(map(int,(v+p) % n))
            if u not in pts:
                pts.add(u)
                queue.append(u)
    assert len(pts) == n
    all_orders, regular = Counter(), Counter()
    for p in pts:
        d = n // gcd(n,*p)
        all_orders[d] += 1
        if np.all((roots @ p) % n != 0):
            regular[d] += 1
    return n, all_orders, regular

rows = []
subfield = set()
for a,r in types:
    n, all_orders, reg = torus(a,2)
    assert all(c % r == 0 for c in reg.values())
    rows.append((n,r,all_orders,reg))
    subfield.update(torus(a,1)[1])
rows.sort(key=lambda t:(t[0],t[1]))
spectrum = set().union(*(set(all_orders) for _,_,all_orders,_ in rows))
reg_orders = set().union(*(set(reg) for _,_,_,reg in rows))
print("Torus rows: |T|, |N:T|, exponent, regular counts {order:count}")
for n,r,all_orders,reg in rows:
    print(n,r,max(all_orders),dict(sorted(reg.items())))
print("Odd orders of subfield group:",sorted(subfield))

def divisors_in_G(*exponents):
    return {d for d in spectrum if any(e % d == 0 for e in exponents)}

# Odd orders: the index-two extensions introduce none. For the unitary
# groups use the three torus partitions of 3; for Sp4 use signed partitions
# of 2. For the Suzuki wreath product take lcm across its two factors.
H_orders = {
    "SU3(8):2": divisors_in_G(9,63,57),
    "PGU3(8):2": divisors_in_G(9,63,57),
    "Sp4(8):2": divisors_in_G(7,9,63,65),
    "Sz(8) wr 2": divisors_in_G(*(lcm(a,b) for a in (5,7,13) for b in (5,7,13))),
    "2F4(2)": subfield,
}
# Include the 5^2 normalizer even if redundant in the maximal list.
for n,r,all_orders,reg in rows:
    if n in (25,81,169,37,109):
        present = set(all_orders) | ({3} if r % 3 == 0 else set())
        possible = {d for d in spectrum if n*r % d == 0}
        assert (possible-present).isdisjoint(reg_orders), (n,possible-present)
        H_orders[f"N(T), |T|={n}"] = present

q = 8
G = q**12 * (q**6+1) * (q**4-1) * (q**3+1) * (q-1)
target = Fraction(89,325)
print("|G| =",G)
for name,present in H_orders.items():
    by_order = Counter()
    for n,r,all_orders,reg in rows:
        for d,c in reg.items():
            if d not in present:
                by_order[d] += Fraction(c,n*r)
    lower = sum(by_order.values(),Fraction())
    assert (G*lower).denominator == 1
    print(name, "absent regular orders:",sorted(by_order),
          "lower:",lower, "gap:",lower-target,
          "survivor:",lower<target)
    for k in range(1,len(by_order)+1):
        choices = [(sum(by_order[d] for d in ds),ds)
                   for ds in combinations(sorted(by_order),k)]
        cert,ds = max(choices)
        if cert >= target:
            print("  short certificate:",[(d,str(by_order[d])) for d in ds],
                  "sum:",cert)
            break
```
