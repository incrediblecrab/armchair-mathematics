```python
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial, lcm, prod
import sympy as sp

t = sp.Symbol("t")

def C(a, b):
    return comb(a, b) if 0 <= b <= a else 0

def cut_matrix(m):
    # D converts (N,A_1,...,A_m) to gamma by inclusion-exclusion.
    D = [[0] * (m + 1) for _ in range((m + 1)//2 + 1)]
    for s in range(1 << m):
        if s & (s >> 1):
            continue
        u = s
        while True:
            cuts = [i + 1 for i in range(m) if u >> i & 1]
            j = u.bit_length()
            mult = factorial(j) // prod(factorial(b-a) for a,b in zip([0]+cuts, cuts))
            D[s.bit_count()][j] += (-1)**(s.bit_count()-u.bit_count()) * mult
            if not u:
                break
            u = (u-1) & s
    return D

def apply(D, a):
    return tuple(sum(x*y for x,y in zip(row,a)) for row in D)

def fall(a, b):
    return factorial(a)//factorial(a-b)

def profile(m, n, k, D, P):
    N = F(C(n-1,m)*(n-k), k)
    A = [N*C(m,j)*F(n*k, (n-j)*(k-j)) for j in range(m+1)]
    G = apply(D, A)
    # Proposed positive expansion in the unrestricted refined stable-descent
    # polynomials on permutations of length m+1, classified by first letter.
    W = [n*C(n-1,m)*fall(m,l) *
         (F(1,fall(k,l+1)) - F(1,fall(n,l+1))) for l in range(m+1)]
    assert min(W) > 0
    assert all(A[j] == sum(W[l]*C(m-l,j-l) for l in range(j+1))
               for j in range(m+1))
    assert G == tuple(sum(W[l]*P[l][i] for l in range(m+1)) for i in range(len(G)))
    return G

def integer_poly(g):
    den = lcm(*(v.denominator for v in g))
    return sp.Poly.from_list([int(den*v) for v in reversed(g)], t, domain=sp.ZZ).primitive()[1]

def dyadic_between(a, b):
    q = 1
    while True:
        v = (sp.floor(q*a)+1)/sp.Integer(q)
        if v < b:
            return v
        q *= 2

def lattice_check():
    r, n = 7, 9
    top = (1 << n)-1
    large = (0b001111111, 0b111111100)
    assert (large[0] & large[1]).bit_count() == r-2
    planes = list(large) + [s for s in range(1<<n) if s.bit_count()==r-1
                            and not any(s & h == s for h in large)]
    flats = [(s,s.bit_count()) for s in range(1<<n) if s.bit_count()<=r-2]
    flats += [(s,r-1) for s in planes] + [(top,r)]
    H = {}
    for s,i in sorted(flats, key=lambda a:-a[1]):
        d = r-i
        h = [0]*(d+1)
        h[d] = (-1)**d
        for u,j in flats:
            if j <= i or s & u != s:
                continue
            e = j-i
            for b,c in enumerate(H[u]):
                for a in range(e+1):
                    h[a+b] -= (-1)**e*c
        if d:
            assert h.pop() == 0
        H[s] = h
    m = r-2
    D = cut_matrix(m)
    P = [apply(D,[C(m-l,j-l) for j in range(m+1)]) for l in range(m+1)]
    gs = [profile(m,n,k,D,P) for k in (6,7)]
    weights = [F(planes.count(-1) + sum(h.bit_count()==k for h in planes)*C(k,r-1),
                 C(n,r-1)) for k in (6,7)]
    assert sum(weights) == 1
    g = tuple(sum(w*v for w,v in zip(weights,col)) for col in zip(*gs))
    assert H[0] == [sum(v*C(r-1-2*i,j-i) for i,v in enumerate(g)) for j in range(r)]
    print("realized (r,n)=(7,9), histogram", {k:sum(h.bit_count()==k for h in planes) for k in (6,7)},
          "gamma", tuple(map(int,g)), "QH*=Z ascending H*", H[0])

lattice_check()
for r in range(7,15):
    m, d = r-2, (r-1)//2
    D = cut_matrix(m)
    P = [apply(D,[C(m-l,j-l) for j in range(m+1)]) for l in range(m+1)]
    if r <= 9:
        direct = [[0]*(d+1) for _ in P]
        for w in permutations(range(m+1)):
            s = sum((w[i]>w[i+1]) << i for i in range(m))
            if not s & (s>>1):
                direct[w[0]][s.bit_count()] += 1
        assert list(map(tuple,direct)) == P
    if r == 7:
        print("rank 7 first-letter basis, ascending coefficients:", P)
    roots = []
    for n in sorted({r,r+4,2*r,4*r}):
        for k in range(r-1,n):
            g = profile(m,n,k,D,P)
            p = integer_poly(g)
            iv = p.intervals(eps=sp.Rational(1,10**12))
            assert p.degree()==d and len(iv)==d and all(b<0 and e==1 for (a,b),e in iv), (r,n,k,iv)
            roots.append([ab for ab,e in iv])
    gaps = [(max(z[i][1] for z in roots), min(z[i+1][0] for z in roots)) for i in range(d-1)]
    assert all(a<b for a,b in gaps), (r,gaps)
    print("rank",r,"profiles",len(roots),"common rational separators",
          tuple(dyadic_between(a,b) for a,b in gaps), flush=True)
```
