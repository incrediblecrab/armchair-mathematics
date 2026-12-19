```python
from math import gcd, isqrt
from fractions import Fraction

def scan(lo, hi):
    square64 = {i*i % 64 for i in range(64)}
    H = 1
    while (H + 1)**3 < hi:
        H += 1
    splits = cf = unit_gaps = relaxed = squares = conv = wins = 0
    best = best_conv = least_h = unit_min_k = None
    for t in range(1, isqrt(hi) + 1, 2):
        T = t**4
        start = max(t, lo//t + 1) | 1
        for r in range(start, hi//t + 1, 2):
            if gcd(r, t) != 1:
                continue
            splits += 1
            q, A = r*t, r**4
            a, b = A, T
            u0, u1, v0, v1 = 1, 0, 0, 1  # immediately after convergent 0/1
            while b > 1 or a % b:
                z, e = divmod(a, b)
                if not e:
                    break
                U, V = z*u1 + u0, z*v1 + v0
                u0, u1, v0, v1 = u1, U, v1, V
                a, b = b, e
                cf += 1
                # e = |U*A - V*T|. For even e, g=2 forces p and k even.
                # For odd e, g=1 gives a nonintegral half-sum.
                g = 2 if e & 1 else 1
                h = (g*e)//2
                m = (g*(U*A + V*T))//2
                k = g*g*U*V
                if k < 2:
                    continue
                if h == 1 and isqrt(k)**2 != k:
                    unit_gaps += 1
                    if unit_min_k is None or k < unit_min_k[0]:
                        unit_min_k = (k, r, t, g, U, V, m)
                if h <= H and h**3 < q and h**24 * k**7 < q**8 and isqrt(k)**2 != k:
                    relaxed += 1
                    if relaxed <= 8:
                        print("passes necessary size bound (r,t,g,U,V,h,k,m):",
                              (r,t,g,U,V,h,k,m), flush=True)
                if m % 64 not in square64:
                    continue
                p = isqrt(m)
                if p*p != m or isqrt(k)**2 == k or gcd(p, k*q) != 1:
                    continue
                squares += 1
                assert p**4 - k*q**4 == h*h
                score = Fraction(q**5, h**6 * p**3 * k)
                row = (r, t, g, U, V, p, q, k, h)
                if best is None or score > best[0]:
                    best = (score, row)
                if least_h is None or h < least_h[0]:
                    least_h = (h, row)
                # The root is below p/q: compare to the mediant with its
                # lower Farey parent x/y, exactly, to certify convergence.
                y = pow(p, -1, q)
                x = (p*y - 1)//q
                is_conv = k*(q+y)**4 > (p+x)**4
                if is_conv:
                    conv += 1
                    if best_conv is None or score > best_conv[0]:
                        best_conv = (score, row)
                if score > 1:
                    M, P = k*q**4, h*h*p*k*q
                    assert is_conv and M*M > P**3
                    wins += 1
                    print("WIN row,M,P,M²,P³:", row, M, P, M*M, P**3, flush=True)
    print("q interval (lo,hi]:", lo, hi)
    print("splits, positive inexact convergents, h=1 nonsquare-k, "
          "necessary-bound passes, eligible squares, surd convergents, wins:",
          splits, cf, unit_gaps, relaxed, squares, conv, wins)
    print("minimum k at h=1 (k,r,t,g,U,V,m):", unit_min_k)
    print("row=(r,t,g,U,V,p,q,k,h)")
    print("minimum h among eligible squares:", least_h)
    print("best exact score before surd convergence:", best)
    print("best exact score among surd convergents:", best_conv)

scan(100_000, 2_000_000)
```
