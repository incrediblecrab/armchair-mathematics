```python
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import sys
import numpy as np
from sympy import Matrix

for root in {Path.cwd(), Path(sys.prefix)/"share/gap/pkg",
             Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg")}:
    if root.is_dir():
        for pat in ("[Cc][Tt][Bb][Ll]*", "tbl/cto*.tbl*", "ctofisc*.tbl*"):
            for p in sorted(root.glob(pat))[:4]:
                print("possible local character-table data:", p)

H = 2**17 * 3**9 * 5**2 * 7 * 11 * 13
G = 2**36 * prod([4095, 513, 255, 63, 33, 3]) // 3

# Fischer's rank-three 3-transposition action of Fi22:
# degree 3510, stabilizer 2.PSU6(2), nontrivial subdegrees 693 and 2816.
n = 3510
K = H // n
subdegrees = (693, 2816)
pair_stabs = [K // k for k in subdegrees]
assert 1 + sum(subdegrees) == n and all(K % k == 0 for k in subdegrees)
assert n % 11 == 1 and all(s % 11 != 0 for s in pair_stabs)
print("Fi22: two-point stabilizer orders:", pair_stabs,
      "; each order-11 element fixes exactly one 3-transposition.")
# An order-11 lift in SU6(2) has one nondegenerate irreducible 5-space
# and a fixed line. Its GU centralizer has surjective determinant on the line.
orbit = [1]
while (-2*orbit[-1]) % 11 not in orbit:
    orbit.append((-2*orbit[-1]) % 11)
assert len(orbit) == 5
gu_c = (2**len(orbit)+1)*(2+1)
su_c = gu_c // 3
psu_c = su_c // 3  # no nonidentity central multiple of the lift has order 11
fi_c = 2 * psu_c  # upstairs a central multiple by the involution has order 22
assert fi_c == 22
print("order-11 orbit modulo 11:", orbit, "; centralizers GU, SU, PSU, Fi22:",
      gu_c, su_c, psu_c, fi_c)
assert all(H % p for p in (17,19)) and fi_c % 3
print("Certified absent orders in Fi22: 17, 19, 33", flush=True)

# Independently count ordinary ambient classes of these orders, including
# their centralizers, without relying on the odd-part mass identity.
I = np.eye(6, dtype=np.int8)
C = 2*I
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    C[i,j] = C[j,i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= C[i]
    S.append(s)
roots = [I[0].copy()]
seen = {roots[0].tobytes()}
for r in roots:
    for s in S:
        v = s @ r
        if v.tobytes() not in seen:
            roots.append(v)
            seen.add(v.tobytes())
R = np.array(roots, dtype=np.int64)
assert len(R) == 72

keys = [I.tobytes()]
words = {keys[0]: ""}
def mat(k):
    return np.frombuffer(k, dtype=np.int8).reshape(6,6)
for k in keys:
    a = mat(k)
    for i,s in enumerate(S,1):
        t = (a @ s).tobytes()
        if t not in words:
            words[t] = words[k] + str(i)
            keys.append(t)
assert len(keys) == 51840
W = np.array([mat(k) for k in keys], dtype=np.int16)
left = set(keys)
CM = Matrix(C.tolist())
Ci3 = np.array((3*CM.inv()).tolist(), dtype=np.int64)
D = 0
for k in keys:
    if k not in left:
        continue
    left.remove(k)
    conj = [k]
    for j in conj:
        a = mat(j)
        for s in S:
            t = (s @ a @ s).tobytes()
            if t in left:
                left.remove(t)
                conj.append(t)
    w = mat(k)
    A = Matrix((I+2*w).tolist())
    d = abs(int(A.det())) // 3
    targets = [m for m in (17,19,33) if d % m == 0]
    if not targets:
        continue
    assert targets == [d]
    # Simply connected rational torus = A^{-1} Z^6 / Z^6.
    # After removing the rational center, quotient instead by the
    # coweight lattice. C changes to fundamental-coweight coordinates.
    B = d * CM * A.inv()
    assert all(x.is_Integer for x in B)
    cols = np.array(B.tolist(), dtype=np.int64).T
    tor = [(0,)*6]
    ss = set(tor)
    for v in tor:
        for c in cols:
            z = tuple(int(i) for i in ((v + c) % d))
            if z not in ss:
                ss.add(z)
                tor.append(z)
    assert len(tor) == d
    gens = [np.array(v) for v in tor if gcd(d,*v) == 1]
    b = gens[0]
    zeros = int(np.count_nonzero((R @ b) % d == 0))
    assert zeros == 0  # unique algebraic maximal torus for each generator
    normal = W[np.all(W @ w == w @ W, axis=(1,2))]
    assert len(normal) * len(conj) == len(W)
    scaled = C @ normal.astype(np.int64) @ Ci3 @ b
    assert np.all(scaled % 3 == 0)
    orb = {tuple(v) for v in ((scaled // 3) % d)}
    assert len(orb) == len(normal) and len(gens) % len(orb) == 0
    classes = len(gens) // len(orb)
    assert G % d == 0
    term = classes*(G//d)
    D += term
    print("order, Weyl word, generator numerator, vanishing roots, "
          "normalizer/torus, ordinary classes, size per class, missed count:",
          d, words[k], b.tolist(), zeros, len(normal), classes, G//d, term)

assert Fraction(D,G) == Fraction(2,17)+Fraction(2,19)+Fraction(2,33)
gap = Fraction(D,G) - Fraction(89,325)
print("certified missed subset:", D, "of", G, "proportion", Fraction(D,G),
      "excess", gap, "integer margin", 325*D-89*G)
```
