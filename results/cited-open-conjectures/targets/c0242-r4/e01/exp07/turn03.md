```python
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np
from sympy import Poly, symbols

# Bound u for ALL radii, not just sampled radii. Write A(M,R), B(M,R)
# for the two cleared moments. An integer common root at (m,r) implies
# m-m0 divides Res_R(A(m0,R),B(m0,R)), for any integer m0 != m.
# Certify that this integer is nonzero modulo p, then bound its size.
P = 1000003
LIMIT = 128
families = defaultdict(list)

def generate(ds=(), w=0):
    if len(ds) == 4:
        ss = [0]
        for d in ds:
            ss += [s+d for s in ss]
        families[w].append((ds, np.array(ss, dtype=np.int64)))
        return
    for d in range(w+1+w%2, LIMIT-w+1, 2):
        generate(ds+(d,), w+d)

generate()

def mul(a, c):
    z = np.zeros(len(a)+1, dtype=np.int64)
    z[1:] = a
    z[:-1] += c*a
    return z % P

def basis(w, m0):
    # Ascending powers of R. The numerator signs cancel (-1)^|S|.
    b = np.ones(1, dtype=np.int64)
    for i in range(1, w+1):
        b = mul(b, m0+i)
    bs = [b]
    for s in range(w):
        c = m0+s+1
        q = np.empty(w, dtype=np.int64)
        q[-1] = b[-1]
        for j in range(w-1, 0, -1):
            q[j-1] = (b[j]-c*q[j]) % P
        assert (b[0]-c*q[0]) % P == 0
        b = mul(q, s-m0)
        bs.append(b)
    sq = [mul(mul(b, s), s) for s, b in enumerate(bs)]
    return np.array(bs), np.array(sq)

def gcd_degree(a, b):
    a, b = b.copy(), a.copy()
    while len(b) > 1:
        inv = pow(int(b[-1]), -1, P)
        while len(a) >= len(b):
            d = len(a)-len(b)
            a[d:] = (a[d:] - (int(a[-1])*inv % P)*b) % P
            a = a[:-1]
            while len(a) and not a[-1]:
                a = a[:-1]
        a, b = b, a
    return 0 if len(b) else len(a)-1

coverage = Counter()
unresolved = []
bounds = {}
for w, cs in sorted(families.items()):
    pending = cs
    for shift in range(1, 9):
        if not pending:
            break
        m0 = w-shift
        bs, sq = basis(w, m0)
        again = []
        for ds, ss in pending:
            a = bs[ss].sum(axis=0) % P
            b = sq[ss].sum(axis=0) % P
            assert a[-1] == b[-1] == 16
            deg = gcd_degree(a, b)
            if deg:
                again.append((ds, ss))
            else:
                coverage[shift] += 1
        pending = again
    unresolved.extend(ds for ds, _ in pending)
    # Each linear factor's coefficient 1-norm is <= 2w at m0 <= w-1.
    # B has the additional factor (R+s)^2 of norm <= (w+1)^2.
    # The Sylvester matrix has w+2 rows from A and w rows from B.
    E = (2*w+2)*(4+w*(2*w-1).bit_length()) + 2*w*w.bit_length()
    # 2^(12u+3) = m+1 <= 2^E + m0+1 < 2^(E+1).
    bounds[w] = (E, (E-3)//12)

print("width limit", LIMIT, "families", sum(map(len, families.values())))
print("coprime specializations modulo", P, "histogram of W-m0", dict(coverage))
print("uncertified", len(unresolved), unresolved[:10])
print("W: (resultant exponent bound, max possible u)",
      {w: bounds[w] for w in (20, 32, 48, 64, 80, 96, 112, 128)})

# Independent exact integer check of the divisibility certificate at the
# smallest width, using the product formulas directly rather than the arrays.
R = symbols("R")
ds, ss = families[20][0]
def specialization(m0):
    from math import prod
    terms = [prod(R+i-m0 for i in range(s)) *
             prod(R+m0+i for i in range(s+1, 21)) for s in map(int, ss)]
    return (Poly(sum(terms), R),
            Poly(sum(v*(R+int(s))**2 for v,s in zip(terms, ss)), R))
a,b = specialization(19)
res = int(a.resultant(b))
assert res and gcd_degree(np.array([int(v)%P for v in reversed(a.all_coeffs())]),
                          np.array([int(v)%P for v in reversed(b.all_coeffs())])) == 0
print("exact sample resultant: strides", ds, "m0", 19, "bit length",
      abs(res).bit_length(), "residue mod", P, res % P)
```
