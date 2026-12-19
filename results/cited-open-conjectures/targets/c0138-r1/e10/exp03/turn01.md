```python
from math import gcd, isqrt
from fractions import Fraction
from collections import Counter, defaultdict

Q = 10**80

def iroot(n, e):
    if e == 2:
        return isqrt(n)
    if e == 4:
        return isqrt(isqrt(n))
    if e >= n.bit_length():
        return 1
    x = 1 << ((n.bit_length() + e - 1) // e)
    while True:
        y = ((e - 1)*x + n // x**(e - 1)) // e
        if y >= x:
            return x
        x = y

def convergents(k, t):
    bits = 640
    while True:
        B = 1 << bits
        n = k << (bits*t)
        L = iroot(n, t)
        assert L**t < n < (L+1)**t
        u, v, w, z = L, B, L+1, B
        x0, x1, y0, y1 = 0, 1, 1, 0
        rows = []
        while v and z:
            a, r = divmod(u, v)
            b, h = divmod(w, z)
            if a != b:
                break
            x0, x1 = x1, a*x1 + x0
            y0, y1 = y1, a*y1 + y0
            if y1 > Q:
                return rows, bits
            if y1 >= 2:
                rows.append((x1, y1))
            u, v, w, z = v, r, z, h
        bits *= 2

# For small exponents, a missing residue bit certifies nonmembership.
sieves = []
for z in (64*9*5*7, 11*13*17, 23*29*31, 43*53, 67*79):
    table = [0]*z
    for m in range(2, 17):
        bit = 1 << m
        for a in range(z):
            table[pow(a, m, z)] |= bit
    sieves.append((z, table))

# Enumerate larger powers directly, retaining every representation.
large = defaultdict(list)
for m in range(17, Q.bit_length()):
    limit = iroot(Q, m)
    assert limit**m <= Q < (limit+1)**m
    for q in range(2, limit+1):
        large[q**m].append((m, q))

masks = {3: 1 << 2, 4: (1 << 2) | (1 << 3),
         6: sum(1 << m for m in range(2, 17))}

def denominator_powers(Y, t):
    mask = masks[t]
    for z, table in sieves:
        mask &= table[Y % z]
        if not mask:
            break
    while mask:
        bit = mask & -mask
        mask ^= bit
        m = bit.bit_length() - 1
        q = iroot(Y, m)
        if q**m == Y:
            yield m, q
    if t == 6:
        yield from large.get(Y, ())

for t in (3, 4, 6):
    integral = roots = nconv = maxbits = wins = ties = 0
    den = Counter()
    simultaneous = Counter()
    eligible = Counter()
    best = {}
    for k in range(5001, 15001):
        if iroot(k, t)**t == k:
            integral += 1
            continue
        roots += 1
        rows, bits = convergents(k, t)
        maxbits = max(maxbits, bits)
        nconv += len(rows)
        for X, Y in rows:
            for m, q in denominator_powers(Y, t):
                den[m] += 1
                p = iroot(X, m)
                if p**m != X:
                    continue
                simultaneous[m] += 1
                assert gcd(p, q) == 1 and q >= 2
                if gcd(p, k) != 1:
                    continue
                eligible[m] += 1
                s = t*m
                # Independently certify p/q as an original-root convergent.
                assert (2*p*q-1)**s < k*(2*q*q)**s < (2*p*q+1)**s
                A, T = X**t, k*Y**t
                d, M = A-T, min(A, T)
                P = abs(d)*p*k*q
                delta = M*M - P**3
                R = Fraction(M*M, P**3)
                record = (k, s, p, q, d, M, P, delta)
                if m not in best or R > best[m][0]:
                    best[m] = (R, record)
                if delta > 0:
                    wins += 1
                    if wins <= 3:
                        print("WITNESS (k,s,p,q,d,M,P,M²-P³):", record, flush=True)
                ties += (delta == 0)
    assert integral + roots == 10000
    print("t,integer_roots,irrational_roots,convergents,max_interval_bits,wins,ties:",
          t, integral, roots, nconv, maxbits, wins, ties)
    print("denominator powers by m:", sorted(den.items()))
    print("simultaneous powers by m:", sorted(simultaneous.items()))
    print("coprime eligible by m:", sorted(eligible.items()))
    for m, (R, rec) in sorted(best.items()):
        print("m, max M²/P³, (k,s,p,q,d,M,P,M²-P³):", m, str(R), rec)
    print("completed t =", t, flush=True)
```
