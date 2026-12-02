```python
from itertools import combinations, permutations
from math import factorial, prod
import sys
import decimal

sys.set_int_max_str_digits(0)
try:
    from flint import fmpz_poly as Poly
except ImportError:
    Poly = None

def tree(xs, one):
    while len(xs) > 1:
        xs = [xs[i] * xs[i+1] for i in range(0, len(xs)-1, 2)] + (xs[-1:] if len(xs) % 2 else [])
    return xs[0] if xs else one

def engine(N, D):
    if Poly is not None:
        def entry(n):
            return tree([Poly([n+1-h, h]) for h in range(1, n+1)], Poly([1]))
        def coeffs(z, d):
            assert z.degree() <= d
            return [int(z[k]) if k <= z.degree() else 0 for k in range(d+1)]
        return entry, coeffs

    # Decimal is used only for exact packed integer arithmetic, never interpolation.
    # Every coefficient has absolute value <= 5! (N+1)^D, also for the pair minors.
    w = len(str(2 * factorial(5) * (N+1)**D))
    B = 10**w
    ctx = decimal.getcontext()
    ctx.prec = (D+3)*w
    ctx.Emax, ctx.Emin = decimal.MAX_EMAX, decimal.MIN_EMIN
    ctx.traps[decimal.Inexact] = True
    Z = decimal.Decimal

    def entry(n):
        leaves = []
        for start in range(1, n+1, 64):
            p = [1]
            for h in range(start, min(start+64, n+1)):
                b = n+1-h
                p = [b*p[0]] + [b*p[k]+h*p[k-1] for k in range(1, len(p))] + [h*p[-1]]
            leaves.append(Z(''.join(str(c).zfill(w) for c in reversed(p))))
        return tree(leaves, Z(1))

    def coeffs(z, d):
        s = format(abs(z), 'f').zfill((d+1)*w)
        assert len(s) == (d+1)*w
        sign, carry, out = (-1 if z < 0 else 1), 0, []
        for end in range(len(s), 0, -w):
            v = int(s[end-w:end]) + carry
            carry = int(v > B//2)
            out.append(sign*(v-carry*B))
        assert not carry
        return out
    return entry, coeffs

def sign(p):
    return (-1)**sum(v > w for i, v in enumerate(p) for w in p[i+1:])

def run(m):
    I = (0, 1, 2, 3, 4)
    J = (0, m, m+1, m*m, m*m+1)
    pairs = list(combinations(I, 2))
    N, D = max(I)+max(J), sum(I)+sum(J)
    entry, coeffs = engine(N, D)
    ns = {i+j for i in I for j in J}
    f = {n: entry(n) for n in sorted(ns)}
    at1 = {n: (n+1)**n for n in ns}
    at2 = {n: factorial(2*n+1)//factorial(n+1) for n in ns}

    small, F = {}, 0
    for x in (m, m*m):
        tested = zeros = negatives = rising = 0
        for u, v in pairs:
            s, t = x+u, x+v
            first = f[s]*f[t+1]
            T = first - f[s+1]*f[t]
            d = s+t+1
            c = coeffs(T, d)
            assert c == c[::-1] and c[0] == (v-u)*factorial(s)*factorial(t)
            assert sum(c) == at1[s]*at1[t+1]-at1[s+1]*at1[t]
            assert sum(a << k for k, a in enumerate(c)) == at2[s]*at2[t+1]-at2[s+1]*at2[t]
            tested += len(c)
            zeros += c.count(0)
            if min(c) < 0 and not negatives:
                k = next(k for k, a in enumerate(c) if a < 0)
                print("WITNESS I,J,k,D,coefficient:", (u,v), (x,x+1), k, d, c[k], flush=True)
            negatives += sum(a < 0 for a in c)
            rising += all(c[k] < c[k+1] for k in range(d//2))
            if (u,v) == (0,1) and c[d//2] > 0:
                raw = coeffs(first, d)
                print("pair (0,1) x, floor(first/T) at k=0,mid:", x,
                      raw[0]//c[0], raw[d//2]//c[d//2], flush=True)
            if x == m:
                small[u,v] = T
            else:
                rem = tuple(i for i in I if i not in (u,v))
                cofactor = 0
                for a,b in combinations(rem, 2):
                    i, = (j for j in rem if j not in (a,b))
                    cofactor += sign((i,a,b,u,v))*f[i]*small[a,b]
                F += cofactor*T
        print("pairs m,x,coefficients,zeros,negatives,rising-minors:",
              m, x, tested, zeros, negatives, rising, flush=True)

    c = coeffs(F, D)
    c0 = prod(factorial(j) for j in J)*prod(b-a for a,b in combinations(J, 2))
    assert c == c[::-1] and c[0] == c0
    for q, val in ((1,at1), (2,at2)):
        direct = sum(sign(p)*prod(val[i+J[p[i]]] for i in I) for p in permutations(I))
        assert direct == (sum(c) if q == 1 else sum(a << k for k,a in enumerate(c)))
    if min(c) < 0:
        k = next(k for k,a in enumerate(c) if a < 0)
        print("WITNESS I,J,k,D,coefficient:", I, J, k, D, c[k], flush=True)
    mid = D//2
    print("rank5 m,D,coefficients,zeros,negatives,rising,mid mod 1000000007:",
          m, D, len(c), c.count(0), sum(a < 0 for a in c),
          all(c[k] < c[k+1] for k in range(mid)), c[mid] % 1000000007, flush=True)
    if c[mid] > 0:
        diag = coeffs(tree([f[i+j] for i,j in zip(I,J)], 1), D)
        print("rank5 m,floor(diagonal product/F) at k=0,mid:",
              m, diag[0]//c[0], diag[mid]//c[mid], flush=True)

print("backend:", "FLINT Z[q]" if Poly is not None else "exact balanced decimal packing", flush=True)
for m in (16, 24, 32):
    run(m)
```
