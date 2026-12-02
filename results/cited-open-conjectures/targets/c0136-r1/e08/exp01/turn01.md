```python
from collections import Counter
from fractions import Fraction
from math import comb, isqrt

G = 50
primes = [p for p in range(2, 2*G+2)
          if all(p % d for d in range(2, isqrt(p)+1))]

def minkowski(n):
    t = 1
    for p in primes:
        d = p-1
        while d <= n:
            t *= p**(n//d)
            d *= p
    return t

T = [minkowski(2*g) for g in range(G+1)]
assert T[G] % 5**31 == 0 and T[G] % 5**32 != 0
unit_inverse = pow(T[G]//5**31, -1, 5)
C = [[comb(m, k) for m in range(k, 3*G+5)] for k in range(3*G+5)]
split_scale = [[T[g]//(T[h]*T[g-h]) for h in range(g+1)]
               for g in range(G+1)]
assert all(T[g] == s*T[h]*T[g-h]
           for g, row in enumerate(split_scale) for h, s in enumerate(row))

# tab[E][g][r][m] = T[ g ] <tau_0^r tau_2^m prod_{e in E} tau_e tau_c>_g
# with c = 3g-2+r-m-sum(e-1), storing c >= max(2,*E).
tab = {}

def build(E):
    j = len(E)
    w = sum(e-1 for e in E)
    floor_c = E[-1] if E else 2
    table = [([], [], [], [])]
    tab[E] = table
    # In genus zero the only stored entry with r <= 4 is <tau_0^4 tau_2>.
    prev4 = [1] if not E else []

    lower = []
    for i, e in enumerate(E):
        rest = E[:i]+E[i+1:]
        K = rest if e == 3 else tuple(sorted(rest+(e-1,)))
        lower.append((tab[K], int(e == 3)))

    subsets = Counter()
    for mask in range(1 << j):
        A = tuple(e for i, e in enumerate(E) if mask & (1 << i))
        B = tuple(e for i, e in enumerate(E) if not mask & (1 << i))
        subsets[A, B] += 1
    splits = [(sum(e-1 for e in A), tab[A[:-1]], int(not A), tab[B], mult)
              for (A, B), mult in subsets.items()]

    for g in range(1, G+1):
        top = 3*g-2-w-floor_c
        # Integrated first KdV: F_01 = F_00^2/2 + F_0000/12.
        # Put the tagged tau_c on the right, removing the factor 1/2.
        H, rem = divmod(T[g], 12*T[g-1])
        assert rem == 0
        u1 = [H*x for x in prev4]
        M = len(u1)-1
        assert M+1 == max(0, top+2)
        for wa, left, drop, right, mult in splits:
            for h in range(max(1, (wa+3)//3), min(g-1, (M+1+wa)//3)+1):
                k = 3*h-1-wa
                assert 0 <= k <= M
                s = mult*split_scale[g][h]*left[h][2][k-drop]
                v, ck = right[g-h][2], C[k]
                for i in range(M-k+1):
                    u1[k+i] += s*ck[i]*v[i]
        for m, z in enumerate(u1):
            u1[m], rem = divmod(z, 2*g+m+j)
            assert rem == 0, (E, g, m, rem)

        # Invert one string equation by raising the tagged exponent.
        u0 = []
        low0 = [(t[g][0], shift) for t, shift in lower]
        for m in range(top+1):
            z = u1[m]
            if m:
                z -= m*(2*g-2+m+j)*u0[m-1]
            for v, shift in low0:
                z -= v[m+shift]
            assert z > 0, (E, g, m)
            u0.append(z)

        rows = [u0, u1]
        for r in (2, 3, 4):
            prev = rows[-1]
            low = [(t[g][r-1], shift) for t, shift in lower]
            row = []
            for m in range(top+r+1):
                dil = 2*g-3+r+m+j
                z = m*dil*prev[m-1] if m else 0
                for v, shift in low:
                    z += v[m+shift]
                if m < len(prev):
                    z += prev[m]
                elif E:
                    # At c=max(E), lowering the tag equals lowering the last satellite.
                    v, shift = low[-1]
                    z += v[m+shift]
                else:
                    # At c=2, lowering the tag produces a dilaton insertion.
                    assert m >= 1
                    z += dil*prev[m-1]
                row.append(z)
            rows.append(row)
        table.append(tuple(rows[:4]))
        prev4 = rows[4]

def v5(x):
    assert x > 0
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v

def experiment():
    build(())
    assert Fraction(tab[()][2][0][1], T[2]) == Fraction(29, 5760)
    assert Fraction(tab[()][2][0][2], T[2]) == Fraction(7, 240)
    hist = Counter()
    best, sharp = 10000, None
    for a in range(3, 51):
        for b in range(a, (150-a)//2+1):
            if (b,) not in tab:
                build((b,))
                if b == 4:
                    x = tab[(4,)][G][0][25]
                    assert v5(x) == 6 and (x//5**6)*unit_inverse % 5 == 2
            build((a, b))
            xs = tab[(a, b)][G][0]
            assert len(xs) == 151-a-2*b
            for m, x in enumerate(xs):
                c = 150-a-b-m
                v = v5(x)
                hist[v] += 1
                if v < best:
                    best, sharp = v, (m, a, b, c, x)
                if x % 15625:
                    F = Fraction(x, T[G])
                    print("COUNTEREXAMPLE (m,a,b,c)", (m,a,b,c),
                          "X mod 15625", x % 15625, "F", F,
                          "denominator valuation", v5(F.denominator), flush=True)
                    return
            if (a,b) == (3,3):
                print("a=b=3:", len(xs), "profiles; min v5(X)", best, flush=True)
        for K in list(tab):
            if len(K) == 2 and K[0] < a:
                del tab[K]
        if a in (3, 10, 20, 30, 40):
            print("through a =", a, "profiles", hist.total(), "min", best, flush=True)
    m,a,b,c,x = sharp
    print("EXHAUSTED", hist.total(), "min v5(X)", best,
          "all X mod 15625 zero", best >= 6)
    print("lowest valuation bins (v5(X),count)", sorted(hist.items())[:5])
    print("sharp (m,a,b,c)", (m,a,b,c),
          "5^(31-min) F mod 5 =", (x//5**best)*unit_inverse % 5)

experiment()
```
