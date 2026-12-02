```python
from fractions import Fraction
from itertools import combinations

V = range(1, 66)
deleted = {(2*j-1, 2*j) for j in range(1, 25)}
E = set(combinations(V, 2)) - deleted
parts = {frozenset(v for v in V if v == u or tuple(sorted((u, v))) not in E)
         for u in V}
assert all(sum(u in p for p in parts) == 1 for u in V)
pairs = sum(len(p) == 2 for p in parts)
assert all(len(p) in (1, 2) for p in parts)
assert all((u, 65) in E for u in range(1, 65))  # dimension 64
d = len(V) - 1

# For a zero-sum vector let m be its positive mass, and b_P its absolute
# mass in part P. Every edge vector has m=1 and b_P<=1. Conversely,
# match its m positive units to its m negative units across distinct parts.
# By Hall deficiency the number left unmatched on each side is
# max(0, max_P(b_P-m)): a set meeting two parts sees all negative units.
# In a maximum matching all unmatched units, if any, belong to one part.
# Each unmatched transfer takes two edges through a vertex outside it.
# Thus membership in sP_G is exactly m<=s and b_P<=s for every part.

# A[p][q] counts assignments of signed coordinates with positive mass p
# and negative mass q. Add one coordinate using row/column prefix sums.
A = [[0]*(d+1) for _ in range(d+1)]
A[0][0] = 1
for n in range(1, len(V)+1):
    above = [0]*(d+1)
    B = []
    for row in A:
        left = 0
        new = []
        for q, a in enumerate(row):
            new.append(a + left + above[q])
            left += a
            above[q] += a
        B.append(new)
    A = B
    if n == len(V)-2:
        outside = A

H = []
for s in range(d+1):
    unrestricted = sum(A[m][m] for m in range(s+1))
    # A violating pair must have opposite signs of magnitudes a,b with
    # a+b>s. Two parts cannot violate since total absolute mass is 2m<=2s.
    one_orientation = sum(outside[m-a][m-b]
                          for m in range(1, s+1)
                          for a in range(1, m+1)
                          for b in range(s+1-a, m+1))
    H.append(unrestricted - 2*pairs*one_orientation)
assert H[:2] == [1, 1 + 2*len(E)]

# Interpolate Q with H(s)=Q((2s+1)^2). Check this representation at all
# 65 nodes, so its validity does not rely on assuming Ehrhart symmetry.
nodes = [(2*s+1)**2 for s in range(d//2+1)]
c = list(map(Fraction, H[:len(nodes)]))
for k in range(1, len(nodes)):
    for j in range(len(nodes)-1, k-1, -1):
        c[j] = (c[j]-c[j-1]) / (nodes[j]-nodes[j-k])

def jet(z):
    value = first = second = 0
    for j in reversed(range(len(nodes))):
        w = z - nodes[j]
        second, first, value = w*second + 2*first, w*first + value, w*value + c[j]
    return value, first, second

assert all(jet((2*s+1)**2)[0] == h for s, h in enumerate(H))
v, u, w = jet(-1)
# F(x)=Q(-x^2), so at 1 its first two derivatives are -2u and 4w-2u.
L = 4*u*u - v*(4*w-2*u)
print("parts:", pairs, "pairs and", len(parts)-pairs, "singletons")
print("H(0), H(1), H(2):", H[:3])
print("floor(512 L):", (512*L)//1)
print("floor(10^12 L):", (10**12*L)//1)
```
