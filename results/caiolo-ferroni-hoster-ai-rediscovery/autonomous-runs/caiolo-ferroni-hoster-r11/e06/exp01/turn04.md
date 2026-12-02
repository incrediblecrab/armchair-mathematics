```python
from itertools import product
from math import comb, gcd

# Independent, uncompressed check of the rank-7 mixed-field case (6,3;2,3).
# A points are the nonzero six-bit vectors; W consists of vectors 1,2,3.
A = {}
level = {0: (0,)}
for rank in range(7):
    nxt = {}
    for mask, vectors in level.items():
        A[mask] = rank
        seen = mask
        for p in range(1, 64):
            if seen & (1 << (p-1)):
                continue
            coset = tuple(p ^ v for v in vectors)
            added = sum(1 << (v-1) for v in coset)
            seen |= added
            if (mask | added) not in nxt:
                nxt[mask | added] = vectors + coset
    level = nxt

points = [p for p in product(range(3), repeat=3) if next((x for x in p if x), 0) == 1]
shared = [(1,0,0), (0,1,0), (1,1,0)]
off = [p for p in points if p[2]]
bits = {p: 1 << i for i,p in enumerate(shared)}
bits.update({p: 1 << (63+i) for i,p in enumerate(off)})
B = {0: 0, sum(bits.values()): 3}
B.update({m: 1 for m in bits.values()})
for n in points:
    line = sum(m for p,m in bits.items() if sum(x*y for x,y in zip(n,p)) % 3 == 0)
    B[line] = 2
assert len(A) == 2825 and len(B) == 27 and len(off) == 9

flats = sorted((i+j-(2 if X & 7 == 7 else int(bool(X & 7))), X, Y)
               for X,i in A.items() for Y,j in B.items() if X & 7 == Y & 7)
index = {(X,Y): k for k,(_,X,Y) in enumerate(flats)}
ranks = [r for r,_,_ in flats]
subA = {X: [Z for Z in A if Z & X == Z] for X in A}
subB = {Y: [Z for Z in B if Z & Y == Z] for Y in B}
lower = []
for k,(_,X,Y) in enumerate(flats):
    below = sorted((index[U,V] for U in subA[X] for V in subB[Y]
                    if U & 7 == V & 7), reverse=True)
    assert below[0] == k
    lower.append(below[1:])

# Compute every individual mu(F,G) by convolution, column by column.
# Group the definition-derived chain formula (Thm 4.1) by its penultimate flat.
H = [[1]]
mu = [0]*len(flats)
chi = [0]*8
chi[7] = 1
for G,R in enumerate(ranks[1:], 1):
    diff = [0]*(R+1)
    for F in lower[G]:
        mu[F] -= 1
    for F in lower[G]:
        m = mu[F]
        mu[F] = 0
        for U in lower[F]:
            mu[U] -= m
        d = R-ranks[F]
        w = (-1)**d * m
        assert w > 0
        if F == 0:
            constant = w
            chi[7-R] += m
        if d >= 2:
            for k,c in enumerate(H[F]):
                diff[k+1] += w*c
                diff[k+d] -= w*c
    for k in range(1,R):
        diff[k] += diff[k-1]
    h = diff[:R]
    h[0] += constant
    assert h == h[::-1]
    H.append(h)

g = []
for j in range(4):
    g.append(H[-1][j]-sum(g[i]*comb(6-2*i,j-i) for i in range(j)))
assert tuple(g) == (393216, 6240960, 11563776, 1710720)
print("flats by rank:", [ranks.count(i) for i in range(8)])
print("strict comparable pairs:", sum(map(len,lower)))
print("empty-trace pairs meeting a deleted direction:",
      sum(1 for _,X,Y in flats if not Y & 7 and B[Y] == 2))
print("chi, H*, Gamma in ascending coefficient order:", chi, H[-1], g)
print("512 Gamma(-1/8), Gamma(-1):",
      sum(v*(-1)**i*8**(3-i) for i,v in enumerate(g)),
      sum(v*(-1)**i for i,v in enumerate(g)))
```
