```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic

LO, HI = 100_000, 3_000_000
sq64 = {i*i % 64 for i in range(64)}

def directions(D, n):
    # (denominator, numerator, absolute linear remainder), including both axes.
    yield 0, 1, D
    w0, z0, w, z = 0, 1, 1, 0
    while n:
        yield w, z, n
        t, r = divmod(D, n)
        D, n = n, r
        w0, w = w, t*w + w0
        z0, z = z, t*z + z0

def scan(m):
    start = monotonic()
    pairs = lines = raw_squares = eligible = convergents = wins = 0
    norm_above_cut = norm_competitive = 0
    best = {}
    def retain(key, num, den, data):
        old = best.get(key)
        if old is None or num * old[1] > old[0] * den:
            best[key] = num, den, data

    for a in range(1, isqrt(HI-m)+1, 2 if m == 2 else 1):
        a2 = a*a
        low = isqrt(max(0, (LO-a2)//m)) + 1
        high = isqrt((HI-a2)//m)
        if m == 1:
            high = min(high, a)  # Interchange conjugates the fourth power.
            low += (low % 2 == a % 2)
        for b in range(low, high+1, 2 if m == 1 else 1):
            if gcd(a, b) != 1:
                continue
            q = a2 + m*b*b
            E, F = a2-m*b*b, 2*a*b
            A, B = E*E-m*F*F, 2*E*F
            C, J = abs(A), abs(B)
            assert LO < q <= HI and q % 2 and A*A+m*B*B == q**4
            pairs += 1
            swap = C < J
            D, n = (J, C) if swap else (C, J)
            q8 = q**8
            cutnum = q8 << 256
            cutbits = cutnum.bit_length()
            for w, z, h in directions(D, n):
                lines += 1
                U, V = (z, w) if swap else (w, z)
                k = U*U + m*V*V
                if k < 2:
                    continue
                # Of the two overall signs, precisely this one gives positive real part.
                x = C*U + m*J*V
                u, v = (U if A > 0 else -U), (-V if B > 0 else V)
                # If x=p², then R^4 < q^8/(m^12 h^24 k^7).
                # Rank this upper bound separately, even when x is not square.
                lb = 12*(m-1) + 24*(h.bit_length()-1) + 7*(k.bit_length()-1)
                if lb < cutbits:
                    den = m**12 * h**24 * k**7
                    if den < cutnum and isqrt(k)**2 != k:
                        norm_above_cut += 1
                        norm_competitive += den < q8
                        retain("largest_upper_bound_fourth_power", q8, den,
                               (a,b,u,v,q,k,h,x,isqrt(x)))
                if x & 63 not in sq64:
                    continue
                p = isqrt(x)
                if p*p != x:
                    continue
                raw_squares += 1
                if isqrt(k)**2 == k or gcd(p,k*q) != 1:
                    continue
                eligible += 1
                assert A*u-m*B*v == p*p and abs(A*v+B*u) == h
                defect = m*h*h
                assert k*q**4-p**4 == defect
                P = defect*p*k*q
                num, den = p**5, (defect*k*q)**3
                assert num*P**3 == den*p**8
                data = (a,b,u,v,q,k,h,p,P)
                retain("largest_square_score", num, den, data)
                # The root is to the right of p/q; use its right Farey parent.
                t = (-pow(p,-1,q)) % q
                r = (p*t+1)//q
                is_conv = k*(q+t)**4 < (p+r)**4
                if is_conv:
                    convergents += 1
                    retain("largest_convergent_score", num, den, data)
                if num > den:
                    assert is_conv
                    wins += 1
                    print("WIN", m, data, "M^2-P^3", p**8-P**3, flush=True)

    print("m", m, "q interval", (LO,HI), "pairs", pairs, "directions", lines,
          "nonsquare-k norm bound > 2^-64", norm_above_cut,
          "norm bound > 1", norm_competitive, "raw squares with k>=2", raw_squares,
          "eligible squares", eligible, "convergents", convergents, "wins", wins,
          "seconds", round(monotonic()-start,2), flush=True)
    for key, (num, den, data) in best.items():
        print(key, Fraction(num,den), data, flush=True)

for m in (1,2):
    scan(m)
```
