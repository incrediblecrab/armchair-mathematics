```python
from itertools import combinations, product
from math import comb
from time import monotonic
import sympy as sp

edges = tuple(combinations(range(4), 2))
y = sp.Symbol("y")

def top_column(k, n, defects):
    r = 2*k
    grid = list(product(range(k+1), repeat=4))
    # Coordinate k denotes a full block. Its rank contribution is already
    # saturated at the kth element, so no intermediate size can be flat.
    def rank(q):
        s = sum(q)
        return min(r, s, *(r-d+s-q[i]-q[j] for (i,j), d in zip(edges, defects)))
    ranks = {q: rank(q) for q in grid}
    flats = {}
    for q in grid:
        j = ranks[q]
        if all(q[i] == k or ranks[q[:i]+(q[i]+1,)+q[i+1:]] > j for i in range(4)):
            flats[q] = j
    top = (k,)*4
    bottom = (0,)*4
    assert flats[top] == r and flats[bottom] == 0
    ext = []
    for ni in n:
        sizes = [*range(k), ni]
        ext.append([[comb(ni-a, b-a) if a <= b else 0 for b in sizes] for a in sizes])

    # Exact Kronecker encoding: chains extend to maximal chains (at most N^r
    # choices), with at most 2^(r+1) subchains per maximal chain. Products of
    # geometric sums along one chain have coefficient sum at most 2^r.
    bits = 5 + r*(3+sum(n).bit_length())
    X = 1 << bits
    C = [(-1)**d * ((X**(d+1)-1)//(X-1)) for d in range(r+1)]
    H = {a: (-X)**(r-j) for a,j in flats.items()}
    for b in sorted(flats, key=flats.get, reverse=True):
        j, hb = flats[b], H[b]
        by_rank = [c*hb for c in C[:j+1]]
        choices = [[(a,ext[i][a][v]) for a in range(v+1)] for i,v in enumerate(b)]
        for a0,w0 in choices[0]:
            for a1,w1 in choices[1]:
                w01 = w0*w1
                for a2,w2 in choices[2]:
                    w012 = w01*w2
                    for a3,w3 in choices[3]:
                        a = (a0,a1,a2,a3)
                        t = flats.get(a)
                        if t is not None and t < j:
                            H[a] -= w012*w3*by_rank[j-t]
    h = [(H[bottom] >> (bits*i)) % X for i in range(r)]
    assert H[bottom] >> (bits*r) == 0 and h == h[::-1] and h[0] > 0
    gam = []
    for i in range(k):
        gam.append(h[i]-sum(gam[j]*comb(r-1-2*j,i-j) for j in range(i)))
    assert all(v > 0 for v in gam)
    return len(flats), tuple(h), tuple(gam)

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), y, domain=sp.QQ)
    sq = P.sqf_part()
    seq = sq.sturm()
    def variations(vals):
        signs = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (sq.degree(), variations([(-1)**f.degree()*f.LC() for f in seq]),
            variations([f.eval(0) for f in seq]), variations([f.LC() for f in seq]))

start = monotonic()
for asymmetric in (False, True):
    for k in (5,6,7):
        u, v = k//2+1, k-(k//2+1)
        n = (k, 8*k, 2*k, k) if asymmetric else (k,)*4
        gs = []
        for lower in (0,1):
            d = (u,v-lower,v,v,v,u)
            nf,h,g = top_column(k,n,d)
            gs.append(g)
            print("k,n,d", k,n,d, "flat types",nf, "G ascending",g,
                  "sqdeg,V(-inf),V(0),V(+inf)",sturm(g), flush=True)
            if k == 5 and not asymmetric:
                print("H ascending", h, flush=True)
        print("delta G (lowered minus tight)", tuple(b-a for a,b in zip(*gs)), flush=True)
print("seconds", round(monotonic()-start,2))
```
