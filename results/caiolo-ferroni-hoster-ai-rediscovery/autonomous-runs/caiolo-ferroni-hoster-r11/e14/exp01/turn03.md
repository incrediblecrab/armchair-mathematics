```python
from itertools import combinations
from math import comb
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

# One full edge 01. The 18 inequivalent markings are indexed by the
# numbers of marks on {0,1} and on {2,3,4,5,6}, respectively.
marks = [(i, j, (1 << i)-1 | (((1 << j)-1) << 2))
         for i in range(3) for j in range(6)]
parts = [()]
for v in range(8):
    bit = 1 << v
    parts = [q for p in parts for q in
             [p+(bit,)] + [p[:k]+(p[k]|bit,)+p[k+1:] for k in range(len(p))]]

# Vertex 7 represents zero. Work in the all-coordinate lattice and keep
# a flat exactly when its zero set is spanned by the retained columns.
pairs = list(combinations(range(8), 2))
clique = [sum(1 << k for k,(u,v) in enumerate(pairs)
              if (s >> u) & (s >> v) & 1) for s in range(256)]
gain = 1 << len(pairs)
layers = [[] for _ in range(8)]
for p in parts:
    r = 8-len(p)
    z = next(b for b in p if b & 128) ^ 128
    plain = sum(clique[b] for b in p)
    layers[r].append((plain | (gain if z & 3 == 3 else 0), z, 0))
    b = next(b for b in p if b & 1)
    if b & 128 or not b & 2:
        continue
    # A connected nonmonochromatic block must use 01. Its two
    # phase classes each contain one endpoint; no third class can attach.
    free = b ^ 3
    s = free
    while True:
        left = s | 1
        mask = (plain ^ clique[b]) | clique[left] | clique[b ^ left] | gain
        layers[r].append((mask, z, 1))
        if not s:
            break
        s = (s-1) & free
layers = [np.array(row, dtype=np.int64).T for row in layers]
assert all(len(set(row[0])) == len(row[0]) for row in layers)

def gamma(m):
    H = {}
    for r in reversed(range(8)):
        f,z,mixed = layers[r]
        h = np.zeros((len(f),18,4), dtype=np.int64)
        if 7-r < 4:
            h[:,:,7-r] = (-1)**(7-r)
        for s in range(r+1,8):
            g,_,uppermixed = layers[s]
            # Inclusion for a fixed representative lift. Entering a mixed
            # block from a plain flat allows all m-1 phase differences.
            # From a mixed flat the difference is already fixed.
            inc = (f[:,None] & g) == f[:,None]
            mult = 1 + (m-2)*(1-mixed[:,None])*uppermixed
            v = (csr_matrix(inc*mult) @ H[s].reshape(len(g),-1)).reshape(h.shape)
            d = s-r
            for k in range(min(d,3)+1):
                h[:,:,k:] -= (-1)**d * v[:,:,:4-k]
        valid = np.array([(z == 0) | ((z & 3) == 3) | ((z & w) != 0)
                          for _,_,w in marks]).T
        H[r] = h*valid[:,:,None]
    g = H[0][0].copy()
    for k in range(4):
        for j in range(k):
            g[:,k] -= comb(6-2*j,k-j)*g[:,j]
    return g

# A chain can enter the mixed state only once: after leaving it, both
# endpoints are in the zero set forever. Hence each flag count, and each
# gamma coefficient, is affine in m. Two evaluations suffice exactly.
A = gamma(2)
B = gamma(3)-A
assert A[0,0] == 720  # K7 graphic matroid plus a coloop at m=2
t,y = sp.symbols("t y")
stats = Counter()
for h,(i,j,_) in enumerate(marks):
    coeff = [int(a)+int(b)*t for a,b in zip(A[h],B[h])]
    poly = sum(c*y**k for k,c in enumerate(coeff))
    D = sp.Poly(sp.discriminant(poly,y),t)
    lead = sp.Poly(coeff[3],t)
    certified = (D.eval(0)>0 and lead.eval(0)>0 and
                 D.count_roots(0,sp.oo)==0 and lead.count_roots(0,sp.oo)==0 and
                 min(A[h])>0 and min(B[h])>=0)
    stats[bool(certified)] += 1
    if h == 0 or not certified:
        print("marks on/off edge:",i,j,"Gamma coefficients in t=m-2:",coeff,
              "Delta(t):",D.as_expr(),"certified:",bool(certified))
print("one-full-edge marking orbits certified for every m>=2:",dict(stats))
print("minimum discriminant at m=2:",
      min(int(sp.discriminant(sum(int(c)*y**j for j,c in enumerate(row)),y)) for row in A))
```
