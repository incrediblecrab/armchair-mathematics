```python
from itertools import combinations, product
from math import comb
import numpy as np
from sympy import Matrix

base = {
    (8,2):(85,2959,5810), (9,2):(146,4883,9362),
    (8,3):(129,9921,47333,14248), (9,3):(231,17025,79356,23483),
    (8,4):(192,31455,306195,317038), (9,4):(360,56332,535649,545471),
}
changes = {
    2:[(-4,-169,-348),(-2,-96,-218),(-1,-52,-136)],
    3:[(-8,-719,-3546,-1082),(-4,-405,-2130,-680),
       (-2,-218,-1252,-422),(-1,-114,-720,-272)],
    4:[(-16,-2980,-29618,-30912),(-8,-1671,-17470,-18822),
       (-4,-897,-10012,-11236),(-2,-468,-5604,-6668),(-1,-240,-3072,-3968)],
}

def deltas(n,m):
    v = changes[m].copy()
    if (n,m) == (9,4):
        v[0] = (-16,-2977,-29589,-30872)
    return v

def gamma_to_H(g,d):
    return tuple(sum(a*comb(d-2*j,i-j) for j,a in enumerate(g)
                     if 0 <= i-j <= d-2*j) for i in range(d+1))

def direct_H(n,m,blocks):
    # Independent stretch construction: a seed basis takes every copy of
    # its elements, and all but one copy of each other series class.
    N, r = n+m, 4+m
    E = (1 << N)-1
    independent = np.zeros(E+1,dtype=bool)
    for C in combinations(range(n),4):
        if C in blocks:
            continue
        fixed = sum(1 << i for i in C) + sum(1 << (i+n) for i in C if i<m)
        options = [(i,i+n) for i in range(m) if i not in C]
        for extra in product(*options):
            B = fixed | sum(1 << i for i in extra)
            assert B.bit_count() == r
            independent[B] = True
    for i in range(N):
        s = 1 << i
        w = independent.reshape(-1,2*s)
        w[:,:s] |= w[:,s:]
    size = np.fromiter((i.bit_count() for i in range(E+1)),dtype=np.int16)
    rk = size * independent
    for i in range(N):
        s = 1 << i
        w = rk.reshape(-1,2*s)
        np.maximum(w[:,s:],w[:,:s],out=w[:,s:])
    x = np.arange(E+1)
    cl = x.copy()
    for i in range(N):
        s = 1 << i
        cl[rk[x | s] == rk] |= s
    flats = np.flatnonzero(cl == x).tolist()
    cl, rk = cl.tolist(), rk.tolist()
    signs = [1-2*(int(k)%2) for k in size]
    H = {F:[0]*max(1,rk[F]) for F in flats}
    for F in flats:
        # Boolean inclusion-exclusion grouped by closure gives mu(F,G).
        mu = {}
        A = E ^ F
        U = A
        while True:
            G = cl[F|U]
            mu[G] = mu.get(G,0) + signs[U]
            if not U:
                break
            U = (U-1) & A
        if F == 0:
            for G,v in mu.items():
                H[G][0] = abs(v)
        h = H[F]
        weights = {}
        for G,v in mu.items():
            q = rk[G]-rk[F]
            assert (-1)**q * v > 0
            if q < 2:
                continue
            # Theorem 4.1, grouped by the penultimate flat F.
            if q not in weights:
                weights[q] = [sum(h[max(0,k-q+1):min(k,len(h))])
                              for k in range(1,len(h)+q-1)]
            for k,c in enumerate(weights[q],1):
                H[G][k] += abs(v)*c
    return tuple(H[E])

def vertices(n,m):
    p = m+1
    rows = [[(4-i)*(j==i)+(i+1)*(j==i+1) for j in range(p)]
            for i in range(4)]
    caps = [comb(m,i)*comb(n-m,3-i) for i in range(4)]
    rows += [[-int(i==j) for j in range(p)] for i in range(p)]
    caps += [0]*p
    A, b = Matrix(rows), Matrix(caps)
    V = set()
    for I in combinations(range(len(rows)),p):
        D = A.extract(I,range(p))
        if D.det() == 0:
            continue
        v = D.inv()*b.extract(I,[0])
        if all(z>=0 for z in b-A*v):
            V.add(tuple(v))
    return V

for n,m in sorted(base):
    g0, ds = base[n,m], deltas(n,m)
    cases = [(set(),g0)]
    for j,dg in enumerate(ds):
        B = tuple(range(j))+tuple(range(m,m+4-j))
        cases.append(({B},tuple(a+b for a,b in zip(g0,dg))))
    if (n,m)==(8,4):
        planes = {C for C in combinations(range(8),4) if C[0]^C[1]^C[2]^C[3]==0}
        for blocks in (planes,
                       {tuple(sorted({3:4,4:3}.get(i,i) for i in C)) for C in planes}):
            g = tuple(a+sum(ds[sum(i<m for i in C)][k] for C in blocks)
                      for k,a in enumerate(g0))
            cases.append((blocks,g))
    for blocks,g in cases:
        H = direct_H(n,m,blocks)
        assert H == gamma_to_H(g,m+3), (n,m,blocks,H,g)
        if len(blocks)>1:
            print("AG",g,"direct H*",H,flush=True)

    V = vertices(n,m)
    polynomials = [tuple(a+sum(b*d[k] for b,d in zip(v,ds))
                         for k,a in enumerate(g0)) for v in V]
    k = len(g0)-1
    def scaled(g,s):
        return sum((-1)**i*a*s**(k-i) for i,a in enumerate(g))
    margins = [min(g[0] for g in polynomials),
               min(-scaled(g,16) for g in polynomials)]
    if k==3:
        margins.append(min(scaled(g,2) for g in polynomials))
    margins.append(min(g[-1] for g in polynomials))
    print((n,m),"independent H* checks",len(cases),"rational vertices",len(V),
          "minima [constant, -16^k G(-1/16), (cubic: 8G(-1/2)), leading]",
          margins,flush=True)
```
