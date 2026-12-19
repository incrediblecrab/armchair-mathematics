```python
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 135
Z, X, E = 10**25, 10**80, 10**18

def experiment(b, q, h):
    # S is F with both leaves deleted. Each class records one representative's
    # parent, multiplicity per parent, and common-prefix lengths with the marks.
    par, mult, size, dep, ps, pl = [-1], [1], [1], [0], [0], [0]
    def add(p, m, s, l):
        par.append(p)
        mult.append(m)
        size.append(m * size[p])
        dep.append(dep[p] + 1)
        ps.append(s)
        pl.append(l)
        return len(par) - 1
    def full(p, m, height, s, l):
        if m:
            for j in range(height):
                p = add(p, m if j == 0 else b, s, l)
    full(0, q - 1, h + 1, 0, 0)
    full(0, b - q, h, 0, 0)
    for long, H in [(False, h), (True, h + 1)]:
        p = 0
        for d in range(1, H):
            s, l = (0, d) if long else (d, 0)
            p = add(p, 1, s, l)
            full(p, b - 1, H - d, s, l)
    k = len(par)
    ws = [h + d - 2*s for d, s in zip(dep, ps)]
    wl = [h + 1 + d - 2*l for d, l in zip(dep, pl)]
    g = [l - s for s, l in zip(ws, wl)]
    n = 1 + sum(size)
    assert n == (b + 1)*(b**h - 1)//(b - 1) + q*b**h
    assert sum(a*v for a, v in zip(size, g)) == (q - 1)*b**h

    def D(x):
        sub = x.copy()
        for i in range(k - 1, 0, -1):
            sub[par[i]] += mult[i]*sub[i]
        y = [sum(a*d*v for a, d, v in zip(size, dep, x))]
        for i in range(1, k):
            y.append(y[par[i]] + sub[0] - 2*sub[i])
        return y

    M = (n*(2*h + 3) + 1)*10**45
    x = [M]*(k + 1)
    for _ in range(150):
        y = [v + w*x[-1] for v, w in zip(D(x[:-1]), ws)]
        y.append(sum(a*w*v for a, w, v in zip(size, ws, x)))
        lo = min(v*Z//u for v, u in zip(y, x))
        hi = max(-(-v*Z//u) for v, u in zip(y, x))
        if hi - lo <= 2:
            break
        x = [v*M//y[0] for v in y]
    else:
        raise ArithmeticError("Perron interval did not converge")
    z = mp.mpf(lo + hi)/(2*Z)

    # Generate trial vectors for (zI-D)^(-1)w using D=d1'+1d'-2H,
    # H_ij=depth(LCA(i,j)). Only the integer residual checks certify them.
    def ksolve(f):
        a, c = [1]*k, [0]*k
        alpha, beta = [0]*k, [0]*k
        for i in range(k - 1, 0, -1):
            p = par[i]
            den = z + 2*a[i]
            alpha[i] = z/den
            beta[i] = (f[i] - f[p] - 2*c[i])/den
            a[p] += mult[i]*a[i]*alpha[i]
            c[p] += mult[i]*(a[i]*beta[i] + c[i])
        v = [f[0]/z]
        for i in range(1, k):
            v.append(alpha[i]*v[par[i]] + beta[i])
        return v

    def moments(v):
        return (sum(a*t for a, t in zip(size, v)),
                sum(a*d*t for a, d, t in zip(size, dep, v)))
    u, v = ksolve(dep), ksolve([1]*k)
    su, du = moments(u)
    sv, dv = moments(v)
    det = (1-su)*(1-dv) - sv*du

    def certified_bilinear(w):
        f = ksolve(w)
        sf, df = moments(f)
        mass = ((1-dv)*sf + sv*df)/det
        depth_mass = (du*sf + (1-su)*df)/det
        t = [int(mp.nint(X*(c + a*mass + b_*depth_mass)))
             for a, b_, c in zip(u, v, f)]
        assert min(t) > 0
        for ti, di, wi in zip(t, D(t), w):
            target = Z*X*wi
            residual = max(abs(endpoint*ti - Z*di - target)
                           for endpoint in (lo, hi))
            assert E*residual <= target
        # At the true z, R is entrywise positive. The verified residual gives
        # t E/[X(E+1)] <= Rw <= t E/[X(E-1)] componentwise.
        pos = sum(a*gi*ti for a, gi, ti in zip(size, g, t) if gi > 0)
        neg = sum(a*gi*ti for a, gi, ti in zip(size, g, t) if gi < 0)
        return (F(E*pos, X*(E+1)) + F(E*neg, X*(E-1)),
                F(E*pos, X*(E-1)) + F(E*neg, X*(E+1)))

    P, Q = certified_bilinear(ws), certified_bilinear(wl)
    J = Q[0] - P[1], Q[1] - P[0]
    schur = Q[0] + P[0], Q[1] + P[1]
    assert J[0] > 0
    if q == 1:
        assert schur[0] <= 0 <= schur[1]
    return n, P, J, schur

def outward(I, factor=F(1)):
    a, b = [v*factor*10**9 for v in I]
    return a.numerator//a.denominator, -((-b.numerator)//b.denominator)

print("All printed intervals have denominator 10^9.")
for b, q, heights in [(2, 1, [2]), (2, 2, [1, 2, 4, 8, 16, 32, 64, 96]),
                      (3, 2, [8, 32]), (8, 2, [8, 32]), (8, 8, [8, 32])]:
    mu = F((q-1)*(b-1), b+1+q*(b-1))
    print("b,q =", b, q, "predicted limits =", mu, mu**2)
    for h in heights:
        n, P, J, schur = experiment(b, q, h)
        print(h, "P/n", outward(P, F(1,n)), "2hJ/n", outward(J, F(2*h,n)))
        if h == 2:
            print("unnormalized P,J,2P+J", outward(P), outward(J), outward(schur))
```
