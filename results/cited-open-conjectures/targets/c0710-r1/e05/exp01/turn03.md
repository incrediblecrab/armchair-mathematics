```python
from collections import defaultdict
from math import gcd, isqrt
from sympy import primerange

# If two roots sum to k*q, c=k*q/2 lies in the root interval.
# Thirteen roots give at least seven distinct (2*x-k*q)^2.
# Their differences are multiples of 4*q, and all lie in [0,4*L^2].
# Thus 6*q <= L^2. Also max+min >= q-L and max >= q/2,
# giving q*(L-56) <= L^2 and L <= 112.
caps = {}
for L in range(1, 113):
    cap = L*L//6
    if L > 56:
        cap = min(cap, L*L//(L-56))
    caps[L] = cap
qcap = max(caps.values())
print("antipodal necessary q ceiling, maximizing diameters:",
      qcap, [L for L in caps if caps[L] == qcap])

# R(77*ell*p) <= 16 even if primes repeat. Check every small exception
# to the new ceiling directly; q>56 implies distinct roots modulo q.
ps = list(primerange(2, qcap//(2*77)+1))
for ell in ps:
    for p in ps:
        q = 77*ell*p
        if ell <= p and q <= qcap:
            roots = [x for x in range(q) if x*x % q == 1]
            print("small exception (ell,p,q,R,roots of 1):", ell,p,q,len(roots),roots)

# Seven of thirteen roots must agree modulo the odd prime power z.
# Write them w+z*u, starting with u=0. Modulo B, the shifted u's
# u+w/z belong to one unit square class, since gcd(z,B)=1.
# If their diameter is v, their square span forces z*v^2 < 56*B.
B = 840
classes = defaultdict(list)
for t in range(B):
    if gcd(t, B) == 1:
        classes[t*t % B].append(t)
print("cofactor classes, roots per class:", len(classes), sorted({len(s) for s in classes.values()}))
for h in range(2, 8):
    best = None
    for a, rs in classes.items():
        ext = rs + [r+B for r in rs]
        for j in range(len(rs)):
            witness = tuple(ext[j:j+h])
            row = (witness[-1]-witness[0], a, witness)
            if best is None or row < best:
                best = row
    v, a, witness = best
    assert all(t*t % B == a for t in witness)
    print("h, minimum diameter, class, witness, necessary z ceiling:",
          h, v, a, witness, (56*B-1)//(v*v))
```
