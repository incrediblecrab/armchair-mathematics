```python
from functools import lru_cache
from itertools import product
from math import prod
import numpy as np

def canonical(p):
    return min(w[i:] + w[:i] for w in (p, p[::-1]) for i in range(len(p)))

@lru_cache(None)
def layout(cap):
    n = len(cap)
    shape = tuple(c + 1 for c in cap)
    def rank(p):
        if 0 not in p:
            return n
        start = p.index(0)
        trees, cyclic = 0, False
        for offset in range(1, n + 1):
            k = p[(start + offset) % n]
            if k == 0:
                trees += not cyclic
                cyclic = False
            elif k == 2:
                cyclic = True
        return n - trees
    ranks = {p: rank(p) for p in product(*(range(s) for s in shape))}
    layers = [[] for _ in range(n + 1)]
    for ix, (p, r) in enumerate(ranks.items()):
        if all(ranks[p[:i] + (v+1,) + p[i+1:]] > r
               for i, v in enumerate(p) if v < cap[i]):
            layers[r].append(ix)
    return shape, tuple(np.array(layer, dtype=int) for layer in layers)

@lru_cache(None)
def chow(k):
    # Independent calculation: Props. 4.6 and 4.7, per fixed upper flat.
    n = len(k)
    shape, layers = layout(tuple(min(v, 2) for v in k))
    size = prod(shape)
    zetas = []
    for r, rows in enumerate(layers):
        f = np.zeros((len(rows), r+1), dtype=object)
        if r == 0:
            f[0, 0] = 1
        for j, z in enumerate(zetas):
            lower = (-1)**(r-j+1) * z[rows, :j+1]
            for a in range(r-j+1):
                f[:, a:a+j+1] += lower
        z = np.zeros((size, n+1), dtype=object)
        z[rows, :r+1] = f
        grid = z.reshape(shape + (n+1,))
        for i, v in enumerate(k):
            axis = np.moveaxis(grid, i, 0)
            if v > 1:
                axis[2] += axis[0] + v*axis[1]
            axis[1] += axis[0]
        zetas.append(z)
    H = np.zeros(n+1, dtype=object)
    for j, z in enumerate(zetas):
        H[n-j:] += (-1)**(n-j) * z[-1, :j+1]
    assert H[n] == 0 and list(H[:n]) == list(H[:n][::-1])
    return tuple(map(int, H[:n]))

def scaled(H, p, q):
    return sum(c*p**j*q**(len(H)-1-j) for j,c in enumerate(H))

examples = {
    (4,2,3,2,5): (513,8000,17784,8000,513),
    (5,5,1,2,1,2,1): (734,50649,396444,749521,396444,50649,734),
    (4,3,2,5,2,7,2): (13444,807852,6005167,11185834,6005167,807852,13444),
    (6,1,6,1,6,1,6): (10346,599671,4406003,8181226,4406003,599671,10346),
}
for k, H in examples.items():
    assert chow(canonical(k)) == H

for n, witnesses in [(5, [(0,1,1),(-1,3,-1),(-1,1,1)]),
                     (7, [(0,1,1),(-1,8,-1),(-1,2,1),(-1,1,-1)])]:
    patterns = sorted({canonical(p) for p in product(range(2),repeat=n) if any(p)})
    allrows, bases = [], []
    for thick in patterns:
        where = [i for i,t in enumerate(thick) if t]
        data = []
        for mask in range(1 << len(where)):
            k = [1]*n
            for b,i in enumerate(where):
                k[i] = 2 + ((mask >> b) & 1)
            data.append(chow(canonical(tuple(k))))
        coeff = np.array(data, dtype=object)
        for j in range(len(where)):
            for m in range(len(data)):
                if m & (1 << j):
                    coeff[m] -= coeff[m ^ (1 << j)]
        allrows.extend(tuple(row) for row in coeff)
        bases.append(tuple(coeff[0]))
    nonzero = [row for row in allrows if any(row)]
    print("rank", n, "patterns",len(patterns),"rows",len(allrows),"nonzero",len(nonzero))
    for p,q,sgn in witnesses:
        a = min(sgn*scaled(row,p,q) for row in nonzero)
        b = min(sgn*scaled(row,p,q) for row in bases)
        print("  x = %d/%d, sign %+d, signed q^(r-1) H minima: nonzero %d, base %d"
              % (p,q,sgn,a,b))
        assert a > 0 and b > 0
print("Four example polynomials independently reproduced.")
```
