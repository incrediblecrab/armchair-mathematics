```python
from itertools import product, combinations
from collections import Counter, defaultdict
from math import comb, lcm

# Independently build the q=4 matroid and check the sharp minimizer against
# every interval in Definition 1.1, without assuming the sufficient region.
q = 4
def mul(x, y):
    p = 0
    while y:
        if y & 1:
            p ^= x
        y >>= 1
        x <<= 1
        if x & 4:
            x ^= 0b111
    return p

def dot(n, p):
    return mul(n[0], p[0]) ^ mul(n[1], p[1]) ^ mul(n[2], p[2])

aff = list(product(range(q), repeat=3))
inf = [(0,1,0), (0,0,1)] + [(1,z,mul(z,z)) for z in range(q)]
A = (1 << len(aff)) - 1
I = ((1 << len(inf)) - 1) << len(aff)
E = A | I
def ip(i):
    return 1 << (len(aff) + i)

marked = {ip(2+z) | ip(0 if (z ^ mul(z,z)) == 0 else 1) for z in range(q)}
planes = {I}
for n in aff:
    if next((x for x in n if x), 0) != 1:
        continue
    base = sum(ip(i) for i,p in enumerate(inf) if dot(n,p) == 0)
    for k in range(q):
        planes.add(base | sum(1 << i for i,p in enumerate(aff) if dot(n,p) == k))
lines = {P & R for P,R in combinations(planes, 2) if (P & R).bit_count() >= 2}
flats = [[0], [1 << i for i in range(E.bit_length())], sorted(lines), sorted(planes), [E]]
a, B, b, t, s = 6, 2, 1, 0, 1
height = {F:0 for row in flats for F in row}
height.update({P:(B if P == I else b) for P in planes})
height.update({L:s for L in marked})
height[E] = a
assert marked <= lines

# Coefficients comparable with a flag are sum_{i in G} w_i - height[G].
# On [F,H], w is supported on H\F with total height[H]-height[F];
# concatenating these witnesses gives the required weights for any flag.
Q = lcm(q*q, q*q-1)
def bits(mask):
    while mask:
        p = mask & -mask
        yield p
        mask ^= p

counts = Counter()
for r in range(4):
    for k in range(r+1, 5):
        for F in flats[r]:
            for H in flats[k]:
                if F & H != F:
                    continue
                middle = [G for row in flats[r+1:k] for G in row if F & G == F and G & H == G]
                w = defaultdict(int)  # all weights multiplied by Q
                def put(mask, amount):
                    assert mask and amount >= 0
                    w[mask & -mask] += amount
                if k-r == 2:
                    for G in middle:
                        put(G ^ F, Q*(height[G]-height[F]))
                elif k-r >= 3 and H == E:
                    if F & A:
                        for p in bits(A & ~F):
                            w[p] = Q//(q*q-1)
                    else:
                        for p in bits(A):
                            w[p] = Q//(q*q)
                        if F == 0:
                            w[ip(0)] = w[ip(1)] = Q
                        else:
                            for L in marked:
                                if L & F:
                                    put(L ^ F, Q)
                        put(I & ~F, Q*B-sum(w[p] for p in bits(I & ~F)))
                elif k-r == 3 and H == I:
                    w[ip(0)] = w[ip(1)] = Q
                elif k-r == 3:
                    for L in marked:
                        if L & H == L:
                            put(L, Q)
                target = Q*(height[H]-height[F])
                put(H ^ F, target-sum(w.values()))
                assert sum(w.values()) == target and all(p & (H ^ F) for p in w)
                for G in middle:
                    assert sum(n for p,n in w.items() if p & G) >= Q*(height[G]-height[F])
                counts[r,k] += 1

V = a**3 - sum(height[P]**3 for P in planes)
X = comb(a-1,3) - sum(comb(height[P],3) for P in planes)
for L in lines:
    c = height[L]
    above = [P for P in planes if P & L == L]
    d = a-sum(height[P] for P in above)
    e = len(above)-1
    V -= c*c*(3*d + 2*e*c)
    X -= comb(c,2)*(d+2*e-1) + 2*e*comb(c,3)
print("flats by rank:", list(map(len,flats)))
print("verified intervals by endpoint ranks:", dict(sorted(counts.items())))
print("total exact interval witnesses:", sum(counts.values()), "common denominator:", Q)
print("direct flat-by-flat (D^3, -chi(-D)):", (V,X))
```
