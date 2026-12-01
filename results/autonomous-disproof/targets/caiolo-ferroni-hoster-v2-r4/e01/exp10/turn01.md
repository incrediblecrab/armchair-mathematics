```python
from math import comb, prod, factorial, gcd
from functools import cache, reduce
from itertools import accumulate

@cache
def G(n, j, q):
    if j < 0 or j > n:
        return 0
    if j == 0 or j == n:
        return 1
    return G(n-1, j-1, q) + q**j * G(n-1, j, q)

def C(j):
    return j*(j-1)//2

def times_gap(h, d, r):
    # h(x) * (x + ... + x^(d-1)), padded to length r
    a = [0]*r
    for i, v in enumerate(h):
        for k in range(1, d):
            a[i+k] += v
    return a

@cache
def full(j, q):
    # Theorem 4.1 grouped by penultimate flat, for the full subspace lattice.
    if j == 0:
        return (1,)
    h = [q**C(j)]*j
    for i in range(1, j-1):
        a = G(j, i, q)*q**C(j-i)
        for k, v in enumerate(times_gap(full(i, q), j-i, j)):
            h[k] += a*v
    return tuple(h)

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*i, k-i) for i, v in enumerate(g)))
    return g

def direct(n, r, q):
    # Independent check: literal signed reversed chi/(x-1), then incidence inversion.
    H = [[1]]
    for t in range(1, r+1):
        N = n if t == r else t
        h = [0]*t
        for i in range(t):
            d = t-i
            chi = [G(N-i, k, q)*(-1)**k*q**C(k) for k in range(d)]
            bar = [(-1)**(d+1)*v for v in accumulate(chi)]
            count = G(N, i, q)
            for k, a in enumerate(H[i]):
                for l, b in enumerate(bar):
                    h[k+l] += count*a*b
        H.append(h)
    return H[-1]

def slice_gamma(q, r):
    # u = z/q^r - 1. Möbius recursion at the truncated top gives
    # |mu(i,top)| = q^C(r-i) G(n-i-1,r-i-1,q).
    # Divide H* by its constant term c, then clear the positive denominator
    # with q^C(r) D, D = product_{1 <= j <= r-2}(z/q^j-1).
    base = [v*q**C(r) for v in gamma([1]*r)]
    parts = []
    for j in range(1, r-1):
        a = G(r-1, j, q)*q**C(r-j)
        parts.append([a*v for v in gamma(times_gap(full(j, q), r-j, r))])
    def at(u):
        z = q**r*(u+1)
        ds = [z//q**j-1 for j in range(1, r-1)]
        D = prod(ds)
        g = [D*v for v in base]
        for den, p in zip(ds, parts):
            w = (z-1)*(D//den)
            g = [v+w*t for v, t in zip(g, p)]
        return g
    return at

def minors(g):
    # f(t)=t^m Gamma(1/t), coefficients ascending in a.
    # B is the Bezout matrix (f(t)f'(s)-f(s)f'(t))/(t-s), in reverse
    # monomial order. Its kth leading minor is lc(f)^(2k) times the
    # kth leading Newton-sum Hermite minor.
    a = g[::-1]
    m = len(a)-1
    b = [(i+1)*a[i+1] for i in range(m)] + [0]
    B = [[0]*m for _ in range(m)]
    for i in range(1, m+1):
        for j in range(i):
            v = a[i]*b[j]-a[j]*b[i]
            for s in range(i-j):
                B[m-i+s][m-1-j-s] += v
    out = []
    prev = 1
    for k in range(m):
        pivot = B[k][k]
        out.append(pivot)
        if k+1 < m and not pivot:
            from sympy import Matrix
            # Reconstruct remaining minors from the original matrix.
            # Not needed for positive-definite cases.
            orig = [[0]*m for _ in range(m)]
            for i in range(1, m+1):
                for j in range(i):
                    for s in range(i-j):
                        orig[m-i+s][m-1-j-s] += a[i]*b[j]-a[j]*b[i]
            return [int(Matrix(orig)[:l,:l].det()) for l in range(1,m+1)]
        for i in range(k+1, m):
            for j in range(i, m):
                v, rem = divmod(B[i][j]*pivot-B[i][k]*B[k][j], prev)
                assert not rem
                B[i][j] = B[j][i] = v
        prev = pivot
    return out

def power_coeffs(values):
    # Exact interpolation at consecutive integers, returning d! times the
    # ordinary coefficients. Positive coefficients certify the full half-line.
    d = len(values)-1
    v = values[:]
    basis = [1]
    p = [0]*(d+1)
    scale = factorial(d)
    for k in range(d+1):
        t = v[0]*scale
        for j, a in enumerate(basis):
            p[j] += t*a
        if k < d:
            v = [b-a for a,b in zip(v,v[1:])]
            basis = [-k*basis[0]] + [a-k*b for a,b in zip(basis,basis[1:])] + [basis[-1]]
            scale //= k+1
    return p

for q in (2, 3, 4):
    for r in range(5, 14):
        at = slice_gamma(q, r)
        for n in (r, r+3):
            h = direct(n, r, q)
            g = gamma(h)
            s = at(q**(n-r)-1)
            assert all(a*g[0] == b*s[0] for a,b in zip(s,g))
            if (q,r,n) == (2,7,10):
                print("example (q,r,n)", (q,r,n), "H* ascending", h,
                      "gamma ascending", g, flush=True)
        m = (r-1)//2
        # The kth Bezout determinant has degree <= 2k(r-2) in u.
        maxdeg = 2*m*(r-2)
        samples = [minors(at(u)) for u in range(maxdeg+2)]
        stats = []
        for k in range(1, m+1):
            d = 2*k*(r-2)
            col = [row[k-1] for row in samples]
            p = power_coeffs(col[:d+1])
            assert sum(a*(d+1)**i for i,a in enumerate(p)) == factorial(d)*col[d+1]
            stats.append((sum(v<0 for v in p), sum(v==0 for v in p)))
        print("q,r", q,r, "all boundary minors positive", all(v>0 for v in samples[0]),
              "negative/zero power coefficients by minor", stats, flush=True)
```
