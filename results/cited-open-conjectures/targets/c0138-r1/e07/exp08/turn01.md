```python
from math import gcd, isqrt
from fractions import Fraction

K, QLO, QHI, TLIM = 10000, 10**7, 10**80, 10**40

def iroot(n, e):
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + e - 1) // e)
    while True:
        y = ((e - 1)*x + n // x**(e - 1)) // e
        if y >= x:
            return x
        x = y

def convergents(u, v, limit):
    # The two rational endpoints strictly enclose the irrational sixth root.
    # Return only after their common CF prefix passes the denominator limit.
    bits = 2*limit.bit_length() + 80
    while True:
        scale = 1 << bits
        target = v << (6*bits)
        lo = iroot(target // u, 6)
        assert u*lo**6 < target < u*(lo + 1)**6
        a, b, c, d = lo, scale, lo + 1, scale
        r0, r1, t0, t1 = 0, 1, 1, 0
        out = []
        while b and d:
            j, rem = divmod(a, b)
            jj, rem2 = divmod(c, d)
            if j != jj:
                break
            r0, r1 = r1, j*r1 + r0
            t0, t1 = t1, j*t1 + t0
            if t1 > limit:
                return out
            out.append((r1, t1))
            a, b, c, d = b, rem, d, rem2
        bits *= 2

sf = bytearray([1]) * (K + 1)
for j in range(2, isqrt(K) + 1):
    for k in range(j*j, K + 1, j*j):
        sf[k] = 0

# Every integer cube passes this sieve; survivors get an exact cube-root test.
mod = 7*9*13
cube_residues = {i**3 % mod for i in range(mod)}
pairs = ncf = in_range = midpoints = small_h = cubes = admissible = wins = 0
best_num, best_den, best_split = 0, 1, None
best_actual = None

for u in range(1, K + 1):
    for v in range(1, K//u + 1):
        k = u*v
        if k < 2 or not sf[k]:
            continue
        pairs += 1
        cf = convergents(u, v, TLIM)
        ncf += len(cf)
        for r, t in cf:
            q = r*t
            if r < t or not (q & 1 and QLO < q <= QHI):
                continue
            in_range += 1
            A, B = u*r**6, v*t**6
            if (A + B) & 1 or A == B:
                continue
            m, h = (A + B)//2, abs(A - B)//2
            midpoints += 1
            small_h += h < q
            # If m=p^3 this is exactly M^2/P^3. Otherwise it is only a
            # diagnostic for the factor split, not a score for a triple.
            num, den = q**9, k*m*h**6
            if num*best_den > den*best_num:
                best_num, best_den = num, den
                best_split = (u, v, r, t, q, h, m)
            if m % mod not in cube_residues:
                continue
            p = iroot(m, 3)
            if p**3 != m:
                continue
            cubes += 1
            assert p**6 - k*q**6 == h*h
            if gcd(p, k*q) != 1 or (p, q) not in convergents(1, k, q):
                continue
            admissible += 1
            M, P = k*q**6, h*h*p*k*q
            assert num*P**3 == den*M**2
            score = Fraction(M**2, P**3)
            row = (score, k, p, q, h, u, v, r, t)
            if best_actual is None or score > best_actual[0]:
                best_actual = row
            if M**2 > P**3:
                wins += 1
                print("WITNESS (score,k,p,q,h,u,v,r,t):", row)

print("squarefree k, ordered pairs, convergents:", sum(sf[2:]), pairs, ncf)
print("odd q in range with r>=t, integral midpoints, h<q:", in_range, midpoints, small_h)
print("cube midpoints, admissible convergents, wins:", cubes, admissible, wins)
print("best actual (score,k,p,q,h,u,v,r,t):", best_actual)
if best_split:
    print("best formal score:", Fraction(best_num, best_den))
    print("its (u,v,r,t,q,h,midpoint):", best_split)
    m = best_split[-1]
    z = iroot(m, 3)
    print("floor cube root, m-z^3, (z+1)^3-m:", z, m-z**3, (z+1)**3-m)
```
