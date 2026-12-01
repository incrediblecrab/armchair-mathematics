```python
from functools import cache
from itertools import product
from math import comb, prod, factorial
import sympy as sp

N = (3, 2, 2)
dims = list(product(*(range(n + 1) for n in N)))

def rank(d, i, j):
    h = sum(d)
    return h + min(5 - d[0] - d[1], j + min(i, 3 - d[0]))

@cache
def gaussian(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n-1, k-1) + q**k * gaussian(q, n-1, k)

@cache
def old_subspaces(q, e, d):
    if any(x > y for x, y in zip(d, e)):
        return 0
    exponent = sum((e[l] - d[l]) * d[m] for l in range(3) for m in range(l+1, 3))
    return q**exponent * prod(gaussian(q, y, x) for x, y in zip(d, e))

def chow(g):
    h = [0] * 7
    for k, c in enumerate(g):
        for j in range(7 - 2*k):
            h[j+k] += c * comb(6-2*k, j)
    return tuple(h)

def compute(q, a, b):
    states = []
    for d in dims:
        next_old = [tuple(x + (l == m) for m, x in enumerate(d))
                    for l in range(3) if d[l] < N[l]]
        for i, j in product(sorted(set(range(min(a, 2)+1)) | {a}),
                            sorted(set(range(min(b, 4)+1)) | {b})):
            r = rank(d, i, j)
            if ((i < a and rank(d, i+1, j) == r) or
                (j < b and rank(d, i, j+1) == r) or
                any(rank(e, i, j) == r for e in next_old)):
                continue
            states.append((r, d, i, j))
    states.sort()
    assert states[0] == (0, (0,0,0), 0, 0) and states[-1] == (7, N, a, b)
    done = []
    for r, e, I, J in states:
        flags = {0: 1}
        aug = [int(r == 0)] + [0]*r
        if r == 7:
            correction = [0]*8
        for t, d, i, j, subflags, subaug in done:
            if t >= r or i > I or j > J:
                continue
            m = old_subspaces(q, e, d)
            if not m:
                continue
            m *= comb(I, i) * comb(J, j)
            if t:
                bit = 1 << (t-1)
                for mask, count in subflags.items():
                    key = mask | bit
                    flags[key] = flags.get(key, 0) + m * count
            gap = r - t
            signed = (-1)**gap * m
            for k, c in enumerate(subaug):
                v = signed * c
                for l in range(gap+1):
                    aug[k+l] -= v
                if r == 7:
                    correction[k+gap] += v
        done.append((r, e, I, J, flags, aug))
    assert flags[1] == (q**7-1)//(q-1) + a + b
    beta = [flags.get(m, 0) for m in range(64)]
    for bit in (1, 2, 4, 8, 16, 32):
        for m in range(64):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[63 ^ s]
    assert tuple(x+y for x,y in zip(aug, correction)) == chow(g) + (0,)
    return tuple(g)

def discr(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

U, V = sp.symbols("u v")
def poly(x):
    return sp.Poly(x, U, V, domain=sp.QQ)

def basis(x, k):
    return prod(x-i for i in range(k)) / sp.Integer(factorial(k))

grid = list(range(17)) + [2**k for k in range(5, 33)]
for q in (2, 3):
    nodes = {(u,v): compute(q, 3+u, 5+v) for u,v in product(range(3), range(5))}
    D = {(i,j): tuple(sum((-1)**(i+j-k-l) * comb(i,k)*comb(j,l)*nodes[k,l][t]
                            for k in range(i+1) for l in range(j+1)) for t in range(4))
         for i,j in nodes}
    P = [sum((D[i,j][t]*poly(basis(U,i)*basis(V,j)) for i,j in D), poly(0))
         for t in range(4)]
    def interp(u, v):
        weights = {(i,j): comb(u,i)*comb(v,j) for i,j in D}
        return tuple(sum(weights[key]*row[t] for key,row in D.items()) for t in range(4))
    assert all(interp(*key) == g for key,g in nodes.items())
    print("q", q, "base gamma", nodes[0,0], "base H*", chow(nodes[0,0]),
          "mixed difference (1,1)", D[1,1], flush=True)
    tested = []
    for u,v in product(grid, repeat=2):
        g = interp(u,v)
        tested.append((discr(g), u, v, min(g)))
    print("grid size, negative/zero discriminants, min (disc,u,v,min_gamma), min gamma:",
          len(tested), sum(x[0]<0 for x in tested), sum(x[0]==0 for x in tested),
          min(tested), min(x[3] for x in tested), flush=True)
    if min(tested)[0] < 0:
        disc,u,v,_ = min(tested)
        g = compute(q, 3+u, 5+v)
        assert disc == discr(g)
        print("WITNESS q,a,b,g,H*,disc:", q,3+u,5+v,g,chow(g),disc)
    delta = discr(P)
    assert delta.eval({U:0,V:0}) == discr(nodes[0,0])
    coeff = delta.coeffs()
    print("shifted discriminant: bidegree, support size, #negative, smallest nonzero, constant:",
          delta.degree_list(),len(coeff),sum(1 for c in coeff if c<0),min(coeff),delta.coeff_monomial(1))
    print("shifted gamma: (support size, smallest nonzero, constant) per coefficient:",
          [(len(p.coeffs()),min(p.coeffs()),p.coeff_monomial(1)) for p in P])
    print("nonzero Newton rows:", [(key,row) for key,row in D.items() if any(row)], flush=True)
```
