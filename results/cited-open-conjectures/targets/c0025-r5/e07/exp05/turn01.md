```python
from fractions import Fraction
from shutil import which
import numpy as np

# Columns are binary vectors. The two bits of each coordinate are
# the coefficients of 1 and w, where w^2=w+1.
m = 3
d = 2*m
N = 1 << d
V = np.arange(N)
E = 1 << np.arange(d)
Q = np.array([sum(bool(x & (3 << (2*i))) for i in range(m)) % 2 for x in V])
B = Q[V[:, None] ^ V] ^ Q[:, None] ^ Q
J = np.array([sum((0, 2, 3, 1)[(x >> (2*i)) & 3] << (2*i)
                  for i in range(m)) for x in V])

def frames(space, cols):
    if len(cols) == d:
        yield cols
        return
    anis = space[Q[space] == 1]
    for v in anis:
        for w in anis[B[v, anis] == 1]:
            perp = space[(B[v, space] | B[w, space]) == 0]
            yield from frames(perp, cols + (int(v), int(w)))

def rank(cols):
    piv = {}
    for x in cols:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

O = list(frames(V, ()))
G = np.array([c for c in O if rank(int(e)^v for e,v in zip(E,c)) % 2 == 0],
             dtype=np.uint8)
P = np.zeros((len(G), N), dtype=np.uint8)
for i,e in enumerate(E):
    P[:,e:2*e] = P[:,:e] ^ G[:,i,None]
assert len(O) == 2*len(G) and len(G) == 25920
inv = P.argsort(axis=1).astype(np.uint8)
lin = np.all(P[:,J[E]] == J[G], axis=1)
anti = np.all(P[:,J[E]] == J[J[G]], axis=1)
H = np.flatnonzero(lin | anti)
assert len(H) == 648 and not anti.any()

weights = np.array([1 << (d*i) for i in range(d)], dtype=np.int64)
keys = G @ weights
remaining = set(map(int,keys[H]))
rows = np.arange(len(G))[:,None]
image = []
while remaining:
    rep = min(remaining)
    h = P[np.flatnonzero(keys == rep)[0]]
    conj = np.unique(P[rows,h[inv[:,E]]] @ weights)
    assert len(G) % len(conj) == 0
    rem = remaining.intersection(map(int,conj))
    remaining -= rem
    k, z = 1, h.copy()
    while not np.array_equal(z,V):
        z = h[z]
        k += 1
    image.append((k,int(conj[0]),len(G)//len(conj),len(rem)))

S = sum(Fraction(1,c) for _,_,c,_ in image)
D = (1-S)*len(G)
print("m=3 |G|, |H|, degree:",len(G),len(H),len(G)//len(H))
print("(order, least packed G-conjugate, parent centralizer, elements in H):")
print(sorted(image))
print("S, delta, D, 325D-89|G|:",S,1-S,D,325*D-89*len(G))
print("Local optional algebra executables:", {x: bool(which(x)) for x in ("gap","sage")})
```
