```python
from itertools import product
from math import comb, prod
import sympy as sp

b = (3, 5, 5, 5, 3)
lo = (1, 3, 6, 9, 12)
hi = (3, 6, 8, 11, 12)
slots = [set(range(s+1, e+1)) for s, e in zip((0,)+lo[:-1], hi)]
assert tuple(map(len, slots)) == b

# Hall's matching-rank formula, independent of the greedy rank algorithm.
hall = []
for m in range(32):
    inside = [i for i in range(5) if m >> i & 1]
    outside = tuple(i for i in range(5) if i not in inside)
    hall.append((len(set().union(*(slots[i] for i in inside))), outside))

def rank(a):
    return min(d + sum(a[i] for i in outside) for d, outside in hall)

x = sp.Symbol("x")
def sturm(H):
    P = sp.Poly.from_list(H[::-1], x, domain=sp.QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    def V(L):
        L = [int(sp.sign(a)) for a in L if a]
        return sum(a != b for a,b in zip(L,L[1:]))
    return Q.degree(), (V([p.LC()*(-1)**p.degree() for p in seq]),
                        V([p.eval(0) for p in seq]), V([p.LC() for p in seq]))

def inverse_anchor(n, expected):
    # A non-full block with >= b_i points cannot occur in a flat:
    # b_i points already span the entire block, by matching to its b_i slots.
    actual = [tuple(range(q))+(s,) for q,s in zip(b,n)]
    types = list(product(*(range(q+1) for q in b)))
    flats = []
    for v in types:
        a = tuple(actual[i][v[i]] for i in range(5))
        h = rank(a)
        if all(a[i] == n[i] or rank(a[:i]+(a[i]+1,)+a[i+1:]) > h
               for i in range(5)):
            flats.append((h,v))
    flats.sort()
    R = [h for h,v in flats]
    ids = {v:i for i,(h,v) in enumerate(flats)}
    assert flats[0] == (0,(0,)*5) and flats[-1] == (12,b)
    tables = [{(a,c):comb(A[a],A[c]) for a in range(len(A))
               for c in range(a+1)} for A in actual]

    # Z[y,w] counts type-w flats below a fixed type-y flat. U=Z^{-1}
    # is the corresponding orbit matrix of the Mobius function.
    # Before sign and division, kernel[y,z] is
    # sum_{w<=y} Z[y,w] U[w,z] x^(R[w]-R[z]).
    U, H = [{0:1}], [[1]]
    intervals = 0
    for y,(h,v) in enumerate(flats[1:], 1):
        K = {}
        for u in product(*(range(k+1) for k in v)):
            w = ids.get(u)
            if w is None or w == y:
                continue
            mult = prod(T[a,c] for T,a,c in zip(tables,v,u))
            for z, mu in U[w].items():
                if z not in K:
                    K[z] = [0]*(h-R[z])
                K[z][R[w]-R[z]] += mult*mu
        uy = {y:1}
        hy = [0]*h
        for z, c in K.items():
            d = h-R[z]
            uy[z] = -sum(c)  # term from w=y; completes the Mobius inverse
            sign = (-1)**d
            assert sign*uy[z] > 0
            q = 0
            for j,a in enumerate(c):
                q -= sign*a  # ascending quotient coefficients under /(x-1)
                for k,vk in enumerate(H[z]):
                    hy[j+k] += q*vk
            assert q == sign*uy[z]
        assert hy == hy[::-1] and hy[0] == (-1)**h*uy[0]
        U.append(uy)
        H.append(hy)
        intervals += len(K)
    H = H[-1]
    g = []
    for i in range(6):
        g.append(H[i]-sum(c*comb(11-2*j,i-j) for j,c in enumerate(g)))
    assert tuple(g) == expected
    sd, vs = sturm(H)
    assert (sd,vs) == (11,(11,0,0))
    print("sizes", n, "flat orbits", len(R), "strict comparable orbit pairs", intervals,
          "Mobius(bottom,top)", U[-1][0], "inverse H* ascending", H,
          "square-free degree", sd, "Sturm variations (-inf,0,+inf)", vs, flush=True)

inverse_anchor(b, (104036,272004885,21672593433,267402597253,686911778732,291562041994))
inverse_anchor((10,5,348,54,3), (19900779810468545,39425882942405907232,
    2797904166509234895750,31975908849921206410962,
    77416750069144785927289,31278444158686668976948))
```
