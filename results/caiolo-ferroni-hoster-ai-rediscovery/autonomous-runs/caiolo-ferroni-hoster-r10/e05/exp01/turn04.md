```python
from itertools import product
from collections import Counter
from math import comb
import sympy as sp

def mask(indices):
    return sum(1 << i for i in indices)

def direct(n, lines):
    E = (1 << n) - 1
    assert all((L & K).bit_count() <= 1
               for i, L in enumerate(lines) for K in lines[:i])
    def primal(S):
        k = S.bit_count()
        return min(k, 2) if k <= 2 or any(S & L == S for L in lines) else 3

    rk = [S.bit_count() - 3 + primal(E ^ S) for S in range(E+1)]
    flats = [S for S in range(E+1) if all(
        rk[S | (1 << i)] > rk[S] for i in range(n) if not S & (1 << i))]
    flatset = set(flats)
    upper = {}
    for F in flats:
        T = E
        ts = []
        while True:
            if T in flatset:
                ts.append(T)
            if T == F:
                break
            T = ((T-1) & (E ^ F)) | F
        upper[F] = ts[::-1]

    # Compute chi^rev interval by interval, with no orbit grouping or D matrix.
    # chi^rev[F,T] = sum_{F<=U<=T} mu[F,U] x^(rk(U)-rk(F)).
    H = {E:(1,)}
    for F in reversed(flats[:-1]):
        ts = upper[F]
        rev = {T:[0]*(rk[T]-rk[F]+1) for T in ts}
        for U in ts:
            mu = 1 if U == F else -sum(rev[U])
            u = rk[U]-rk[F]
            for T in upper[U]:
                rev[T][u] += mu
        h = [0]*(rk[E]-rk[F])
        for T in ts[1:]:
            p = rev[T]
            assert sum(p) == 0
            sign = (-1)**(rk[T]-rk[F])
            q = 0
            for i, c in enumerate(p[:-1]):
                q -= sign*c  # coefficient i of K[F,T]/(x-1)
                for j, v in enumerate(H[T]):
                    h[i+j] += q*v
        assert h == h[::-1]
        H[F] = tuple(h)
    p = H[flats[0]]
    m = len(p)-1
    g = []
    for k in range(m//2+1):
        g.append(p[k]-sum(v*comb(m-2*j,k-j) for j,v in enumerate(g)))
    return sorted(Counter(rk[F] for F in flats).items()), p, tuple(g)

vec = [v for v in product(range(3), repeat=3) if any(v) and next(c for c in v if c)==1]
pts = [v for v in vec if v != (1,0,0)]
plane = [mask(i for i,v in enumerate(pts) if sum(a*b for a,b in zip(v,w))%3 == 0)
         for w in vec]
assert Counter(L.bit_count() for L in plane) == {3:4, 4:9}

P0 = (165,63722,1239001,3127382,631621)
delta = {3:(-1,-494,-11616,-34304,-7936),
         4:(-4,-1955,-44367,-125258,-27589),
         10:(-120,-45304,-866207,-2155289,-429682)}
t = sp.symbols("t")
for name,lines in [("PG(2,3) minus (1:0:0)",plane),
                   ("10-line plus incident 3-line",[mask(range(10)),mask((0,10,11))])]:
    counts,h,g = direct(12,lines)
    predicted = tuple(c+sum(delta[L.bit_count()][j] for L in lines) for j,c in enumerate(P0))
    assert predicted == g
    f = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    sq = f.sqf_part()
    st = sq.sturm()
    signs = [[int(sp.sign(z)) for z in col] for col in
             ([p.LC()*(-1)**p.degree() for p in st],
              [p.eval(0) for p in st], [p.LC() for p in st])]
    def variations(s):
        s = [i for i in s if i]
        return sum(a != b for a,b in zip(s,s[1:]))
    print(name, "flats by rank", counts, "H* ascending", h, "Gamma ascending", g,
          "square-free degree", sq.degree(), "Sturm signs", signs,
          "variations", list(map(variations,signs)), flush=True)
```
