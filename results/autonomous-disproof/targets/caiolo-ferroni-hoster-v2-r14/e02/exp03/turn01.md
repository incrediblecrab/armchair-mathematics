```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction

# Core: retain the inverse images of h directions in V/P, including the
# whole spine P=<e1,e2,e3>. Q=<e3,e4,e5> projects onto V/P.
# W denotes the full quotient; 0 denotes its zero subspace.
W = -1

def dim(L):
    return 2 if L == W else int(L != 0)

def meet(L, Z):
    if L == W:
        return Z
    if Z == W or L == Z:
        return L
    return 0

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

def diff2(grid):
    rows = [newton(row) for row in grid]
    return list(map(list, zip(*(newton(list(col)) for col in zip(*rows)))))

def gamma_table(q, h, sizes=range(3)):
    assert 2 <= h <= q+1
    @cache
    def gauss(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return gauss(n-1, k-1) + q**k * gauss(n-1, k)

    def subs(L):
        if L == W:
            return range(-1, q+2)
        return (0, L) if L else (0,)

    def canon(L):
        return L if L <= 0 else (1 if L <= h else h+1)

    # Type of a rational subspace S:
    # a=dim(S intersect P), c=dim(S intersect P intersect Q),
    # L=image(S), Z=image(S intersect Q), under projection modulo P.
    top = (3, 1, W, W)

    @cache
    def old_below(upper):
        a, c, L, Z = upper
        counts = Counter()
        for l in subs(L):
            if l > h:
                continue  # Non-retained line: its preimage trace cannot span.
            J = meet(l, Z)
            j = dim(J)
            for z in subs(J):
                loss = j-dim(z)
                for cc in range(c+1):
                    for aa in range(cc, a-c+cc+1):
                        k = a-aa-c+cc
                        if loss > k:
                            continue
                        # Choose the intersection A' with S intersect P.
                        # The remaining subspace is a graph over l; its
                        # induced map on J modulo (A'+S intersect P intersect Q)
                        # has prescribed kernel z.
                        ways = (gauss(c, cc) * gauss(a-c, aa-cc)
                                * q**((c-cc)*(aa-cc) + (c-cc)*j
                                      + (a-aa)*(dim(l)-j))
                                * prod(q**k-q**u for u in range(loss)))
                        counts[aa, cc, canon(l), canon(z)] += ways
        assert counts[upper] == 1
        return counts

    def flag_gamma(m, n):
        @cache
        def lifts(S):
            a, c, L, Z = S
            b = c + dim(Z)
            choices = []
            for i in ([m] if a == 3 else range(min(m, 2-a)+1)):
                for j in ([n] if b == 3 else range(min(n, 2-b)+1)):
                    r = a + dim(L) + (i if a < 3 else 0) + (j if b < 3 else 0)
                    if 0 < r < 5:
                        choices.append((i, j, r))
            return choices

        @cache
        def flags(S, i, j, r):
            alpha = [0]*16
            alpha[0] = 1
            for T, mult in old_below(S).items():
                for ii, jj, t in lifts(T):
                    if t >= r or ii > i or jj > j:
                        continue
                    w = mult * comb(i, ii) * comb(j, jj)
                    bit = 1 << (t-1)
                    child = flags(T, ii, jj, t)
                    for mask in range(bit):
                        alpha[mask | bit] += w*child[mask]
            return alpha

        beta = flags(top, m, n, 5).copy()
        for bit in (1, 2, 4, 8):
            for mask in range(16):
                if mask & bit:
                    beta[mask] -= beta[mask ^ bit]
        return beta[15], beta[14]+beta[13]+beta[11], beta[10]

    return [[flag_gamma(m, n) for n in sizes] for m in sizes]

def fit_mn(table):
    return [diff2([[v[k] for v in row] for row in table]) for k in range(3)]

def evaluate(coeff, m, n):
    return tuple(sum(t[i][j]*comb(m,i)*comb(n,j)
                     for i,j in product(range(3), repeat=2)) for t in coeff)

def disc(v):
    a,b,c = v
    return b*b-4*a*c

# Check the unperturbed full geometry against its known subspace counts,
# and check the interpolation outside the 3-by-3 fitting grid.
for q,h in [(2,3),(3,2)]:
    direct = gamma_table(q,h,range(4))
    coef = fit_mn([row[:3] for row in direct[:3]])
    assert all(evaluate(coef,m,n)==direct[m][n]
               for m,n in product(range(4),repeat=2))
    if h == q+1:
        assert direct[0][0][0] == q**10
    print("check q,h; Gamma(0,0), Gamma(3,3):",
          q,h,direct[0][0],direct[3][3])

# Interpolate D in u,m,n, with q=q0+2u and h=floor(q/2)+1.
# For the nine fixed-size matroids the flag counts are polynomials in u
# from the graph counts. They are O(q^10): forgetting new labels maps a
# flag to a possibly repeated rational subspace flag, with bounded fibers.
# Thus Gamma has u-degree <=10 and D has u-degree <=20.
for q0 in (2,3):
    Ds = []
    Gs = []
    best = None
    for u in range(23):
        q = q0+2*u
        h = q//2+1
        g = fit_mn(gamma_table(q,h))
        Gs.append(g)
        assert tuple(t[2][2] for t in g) == (1,11,5)
        Ds.append(diff2([[disc(evaluate(g,m,n)) for n in range(5)]
                         for m in range(5)]))
        sizes = sorted({0,1,2,q//2,q,2*q,q*q//2,q*q,2*q*q,q**3,q**4})
        for m,n in product(sizes,repeat=2):
            a,b,c = evaluate(g,m,n)
            ratio = Fraction(b*b,4*a*c)
            if best is None or ratio < best[0]:
                best = (ratio,q,m,n,(a,b,c))
    dn = {(k,i,j):v for i,j in product(range(5),repeat=2)
          for k,v in enumerate(newton([d[i][j] for d in Ds])) if v}
    assert max(k for k,i,j in dn) <= 20
    negatives = sorted((idx,v) for idx,v in dn.items() if v<0)
    print("parity q0:",q0,"D nonzero / negative:",len(dn),len(negatives),
          "constant:",dn[0,0,0],"smallest nonzero:",min(dn.values()))
    print("first negative Newton coefficients:",negatives[:12])
    print("smallest sampled B^2/(4AC), q,m,n,Gamma:",best)
    print("degree and leading coefficient in q of each mixed difference:")
    from math import factorial
    for i,j in product(range(3),repeat=2):
        desc = []
        for t in range(3):
            col = newton([g[t][i][j] for g in Gs])
            d = max(k for k,v in enumerate(col) if v)
            assert d <= 10
            desc.append((d,str(Fraction(col[d],2**d*factorial(d)))))
        print((i,j),desc)
```
