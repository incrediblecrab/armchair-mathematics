```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb, gcd, prod

RMAX = 10
NMAX = 24

def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p

def primitive(p):
    p = trim(p)
    g = gcd(*p) if p else 1
    return [v // g for v in p]

def negrem(p, b):
    p = list(p)
    while len(p) >= len(b):
        k, h, c = len(p) - len(b), p[-1], b[-1]
        p = [abs(c) * v for v in p]
        for j, v in enumerate(b):
            p[k+j] -= (1 if c > 0 else -1) * h * v
        p = primitive(p)
    return [-v for v in p]

def variations(vals):
    s = [v > 0 for v in vals if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    p = primitive(g)
    assert p
    zeros = 0
    while p[0] == 0:
        p = p[1:]
        zeros += 1
    d = len(p) - 1
    if d == 0:
        return zeros, 0, 0, 0, 0
    seq = [p, primitive([i*p[i] for i in range(1, len(p))])]
    while (rem := negrem(seq[-2], seq[-1])):
        seq.append(rem)
    gd = len(seq[-1]) - 1
    if gd:
        from sympy import Poly, symbols
        t = symbols("t")
        sf = Poly.from_list(p[::-1], t).sqf_part()
        _, sd, _, vm, vz = sturm([int(a) for a in sf.all_coeffs()[::-1]])
        assert sd == d - gd
        return zeros, sd, gd, vm, vz
    vm = variations([s[-1] * (-1)**(len(s)-1) for s in seq])
    vz = variations([s[0] for s in seq])
    return zeros, d, 0, vm, vz

# Gamma coefficients of W_j, centered at j/2:
# (1+x+...+x^j)/(1+x)^j satisfies u_j=u_{j-1}-t*u_{j-2}.
W = [tuple((-1)**(j+i) * comb(j-i, i) for i in range(j//2+1))
     for j in range(RMAX+1)]

def combine(sums, m):
    out = [0] * (m//2 + 1)
    for k in range(m+1):
        for i, v in enumerate(sums[k]):
            for j, w in enumerate(W[m-k]):
                out[i+j] += v*w
    return tuple(out)

def ordinary(g, m):
    return tuple(sum(v*comb(m-2*i, j-i) for i, v in enumerate(g)
                     if 0 <= j-i <= m-2*i) for j in range(m+1))

def screen(q):
    eta = (-1)**((q-1)//2)
    @cache
    def gauss(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return gauss(n-1, k-1) + q**k * gauss(n-1, k)

    def dets(b):
        return (1, -1) if b else (1,)

    def flat(b, s):
        return b == 0 or b >= 3 or (b == 2 and eta*s == 1)

    @cache
    def order(b, s):
        if b == 0:
            assert s == 1
            return 1
        m = b//2
        if b % 2:
            return 2*q**(m*m)*prod(q**(2*i)-1 for i in range(1, m+1))
        return (2*q**(m*(m-1))*(q**m-eta**m*s)
                *prod(q**(2*i)-1 for i in range(1, m)))

    def lines(b, s):
        if b < 2:
            return 0
        return ((q**(b-1)-1)//(q-1)
                + (0 if b%2 else eta**(b//2)*s*q**(b//2-1)))

    @cache
    def quotient_subspaces(k, s):
        # (radical dimension, nondegenerate dimension, determinant character, count)
        out = []
        l, nl = 0, 1
        while nl and l < RMAX:
            h, z = k-2*l, s*eta**l
            for b in range(min(h, RMAX-1-l)+1):
                for u in dets(b):
                    v = z*u
                    if h == b and v != 1:
                        continue
                    cnt, rem = divmod(order(h, z), order(b, u)*order(h-b, v))
                    assert rem == 0
                    out.append((l, b, u, nl*cnt))
            nl, rem = divmod(nl*lines(h, z), (q**(l+1)-1)//(q-1))
            assert rem == 0
            l += 1
        return out

    J = {}
    hist = defaultdict(Counter)
    closest = {}
    deficits = []
    for n in range(NMAX+1):
        for k in range(n+1):
            a = n-k
            for s in dets(k):
                if not flat(k, s):
                    continue
                key = (a, k, s)
                counts = Counter()
                totals = [0]*min(n+1, RMAX)
                for l, b, u, c in quotient_subspaces(k, s):
                    for e in range(min(a, RMAX-1-l-b)+1):
                        d = e+l+b
                        cnt = c*gauss(a, e)*q**((a-e)*(l+b))
                        totals[d] += cnt
                        if flat(b, u):
                            counts[e+l, b, u] += cnt
                assert totals == [gauss(n, d) for d in range(len(totals))]
                sums = [[0]*(d//2+1) for d in range(RMAX)]
                f = [0]*RMAX
                for T, mult in counts.items():
                    d = T[0]+T[1]
                    if d == n:
                        assert T == key and mult == 1
                        continue
                    f[d] += mult
                    for i, v in enumerate(J[T]):
                        sums[d][i] += mult*v
                if n < RMAX:
                    J[key] = (1,) if n == 0 else tuple(-v for v in combine(sums, n))
                for r in range(5, min(n, RMAX)+1):
                    g = combine(sums, r-1)
                    z, sd, gd, vm, vz = sturm(g)
                    sig = (len(trim(g))-1, z, sd, gd, vm, vz)
                    hist[r][sig] += 1
                    if vm-vz != sd or any(v < 0 for v in g):
                        deficits.append((q, n, key, r, g, sig))
                    if r in (5, 6) and g[0]*g[2] > 0:
                        ratio = Fraction(g[1]**2, 4*g[0]*g[2])
                        if r not in closest or ratio < closest[r][0]:
                            closest[r] = (ratio, n, key, g)
                    if (q, n, a, k, s, r) == (3, 5, 1, 4, -1, 5):
                        print("sample diag(1,1,1,2,0) over F3:",
                              "flats", f[:r]+[1], "G", g, "H", ordinary(g, r-1),
                              "Sturm", sig, flush=True)
    print("q =", q, "by r: (degree, zero multiplicity, nonzero square-free degree,"
          " nonzero gcd degree, V(-inf), V(0)) -> count",
          {r:dict(h) for r,h in hist.items()}, flush=True)
    for r, entry in closest.items():
        rat, n, key, g = entry
        print("min B^2/(4AC)", q, r, str(rat), "n,(a,k,det)", n, key, "G", g)
    print("deficit count", len(deficits), "first", deficits[:1], flush=True)

for q in (3, 5, 7, 9, 11):
    screen(q)
```
