```python
from math import factorial, gcd
from functools import lru_cache
import sys

sys.set_int_max_str_digits(0)
K = 19
gaps = (0, 1, 2, 4, 8)
scale = 10**15

# Regenerate the needed columns offline from Gessel's exact determinant.
# Put w=1/z, A=I_0(2z), y=I_1(2z)/A. Then I_r(2z)/A is
# a polynomial in w,y by the Bessel recurrence.
def determinants(w, y):
    b = [1, y]
    for r in range(1, K - 1):
        b.append(b[-2] - r*w*b[-1])
    older, old = [1]*(K+1), b
    main = [1, 1]
    for size in range(2, K+1):
        new = []
        for j in range(K-size+1):
            if older[j]:
                v, rem = divmod(old[j]**2 - old[abs(j-1)]*old[j+1], older[j])
                assert rem == 0
            else:
                from sympy import Matrix
                v = int(Matrix(size, size, lambda a, c: b[abs(j+a-c)]).det())
            new.append(v)
        main.append(new[0])
        older, old = old, new
    return main

# Integer-grid Newton interpolation, returned in the ordinary power basis.
def interpolate(v, start):
    out, basis, fac = [0]*len(v), [1], 1
    for d in range(len(v)):
        if not any(v):
            break
        a, rem = divmod(v[0], fac)
        assert rem == 0
        if a:
            for i, t in enumerate(basis):
                out[i] += a*t
        node = start+d
        basis = [p-node*q for p, q in zip([0]+basis, basis+[0])]
        fac *= d+1
        v = [b-a for a, b in zip(v, v[1:])]
    return out

# Each determinant term has y-degree <= l and w-degree
# <= max_perm sum_i |i-perm(i)| <= floor(l^2/2).
grid = [[determinants(w, y) for y in range(2, K+3)]
        for w in range(1, K*K//2+2)]
check = determinants(-3, 23)

def cumulative(l, N):
    D = l*l//2
    in_y = [interpolate([grid[i][j][l] for j in range(l+1)], 2)
            for i in range(D+1)]
    terms = {}
    check_value = 0
    for j in range(l+1):
        cs = interpolate([v[j] for v in in_y], 1)
        for p, c in enumerate(cs):
            if c:
                assert (p+j) % 2 == 0
                terms.setdefault((p+j)//2, []).append((j, c))
                check_value += c*(-3)**p*23**j
    assert check_value == check[l]
    E = max(terms)

    # t=z^2, B=z I_1(2z), theta=t*d/dt. theta A=B, theta B=tA.
    # F[s][j]=(s!)^2 [t^s] A^(l-j) B^j.
    F = [[1]+[0]*(l+1)]
    for s in range(1, N+E+1):
        prev, cur = F[-1], [0]*(l+2)
        for j in range(l, -1, -1):
            q, rem = divmod((l-j)*cur[j+1], s)
            assert rem == 0
            cur[j] = q + (j*s*prev[j-1] if j else 0)
        F.append(cur)

    # A^l w^p y^j = t^(-(p+j)/2) A^(l-j) B^j.
    rows = []
    terms = [terms.get(e, ()) for e in range(E+1)]
    for s in range(N+1):
        acc = 0
        for e in range(E, -1, -1):
            row = F[s+e]
            acc += sum(c*row[j] for j, c in terms[e])
            if e:
                acc, rem = divmod(acc, (s+e)**2)
                assert rem == 0
        rows.append(acc)
    return rows

P = [None]
def scan(k, lo, hi):
    d = 2*k
    @lru_cache(maxsize=64)
    def coeff(a, b):
        if a == b:
            return P[k][a]**2 + 2*sum(P[i][a]*P[d-i][b] for i in range(1,k))
        return sum(P[i][a]*P[d-i][b] for i in range(1,d))

    best = None
    negative = zero = ties = 0
    for n in range(lo, hi+1):
        for h in gaps:
            m = n-h
            B = coeff(m, n)
            delta = coeff(m-1, n+1)-B
            assert B > 0
            if delta < 0:
                if not negative:
                    print("WITNESS (m,n,d), exact coefficient:",
                          (m,n,d), delta, flush=True)
                negative += 1
            zero += delta == 0
            cmp = -1 if best is None else delta*best[1]-best[0]*B
            if cmp < 0:
                best = (delta, B, m, n)
                ties = 1
            elif cmp == 0:
                ties += 1
    delta, B, m, n = best
    g = gcd(delta, B)
    print("k, range, cases, negative, zero, minimizer(m,n), multiplicity, "
          "floor(10^15*(Rmin-1)), reduced (numerator,denominator) mod 1000000007:",
          k, (lo,hi), (hi-lo+1)*len(gaps), negative, zero, (m,n), ties,
          scale*delta//B, (((delta+B)//g)%1000000007,(B//g)%1000000007),
          flush=True)
    print("diagonal (n, floor(10^15*(R-1))):",
          [(n, scale*(coeff(n-1,n+1)-coeff(n,n))//coeff(n,n))
           for n in (50,250,999,1000,4000) if lo <= n <= hi], flush=True)

previous = [1]+[0]*4001
paper10 = [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
for l in range(1,K+1):
    N = 4001 if l <= 5 else 1000
    u = cumulative(l,N)
    col = [a-b for a,b in zip(u,previous)]
    assert len(col) == N+1 and min(col) >= 0
    assert col[10] == (paper10[l-1] if l <= 10 else 0)
    assert u[l] == factorial(l) and u[l+1] == factorial(l+1)-1
    if l == 2:
        catalan = 1
        for s, value in enumerate(u):
            assert value == catalan
            catalan = catalan*(4*s+2)//(s+2)
    P.append(col)
    previous = u
    if l >= 3 and l % 2:
        k = (l+1)//2
        scan(k,50,999)
        if k <= 3:
            scan(k,1000,4000)
```
