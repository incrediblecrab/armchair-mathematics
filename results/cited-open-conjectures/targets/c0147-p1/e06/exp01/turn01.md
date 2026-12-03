```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

# Conjugate the four vertical Pieri strips. At parameters (q^2,q)
# their weights are the horizontal branching weights, Eq. (22).
@cache
def psi(big, small):
    f = Counter()
    for i, s in enumerate(small):
        if big[i] == s:
            continue
        for j in range(1, s + 1):
            hs = sum(r >= j for r in small)
            hb = sum(r >= j for r in big)
            if hs != hb:
                continue
            leg = hs - i - 1
            x = 2 * (s - j) + leg + 1
            y = 2 * (big[i] - j) + leg + 1
            f[x] += 1
            f[y + 1] += 1
            f[x + 1] -= 1
            f[y] -= 1
    return tuple((j, e) for j, e in sorted(f.items()) if e)

def apply_factors(v, f):
    # Exact power series: multiply by prod_j (1-q^j)^f[j].
    for j, e in f.items():
        if e > 0:
            for _ in range(e):
                for i in range(len(v) - 1, j - 1, -1):
                    v[i] -= v[i - j]
        elif e < 0:
            for _ in range(-e):
                for i in range(j, len(v)):
                    v[i] += v[i - j]

def test(m):
    b = 4*m
    rho = (3*m, 2*m, 2*m, m)  # mu'
    n = sum(rho)
    mu = (4,)*m + (3,)*m + (1,)*m
    D = sum(r-j + 2*(sum(s >= j for s in mu)-i) - 1
            for i, r in enumerate(mu) for j in range(1, r+1))
    T = D + 4
    hooks = [2*(r-j) + sum(s >= j for s in rho)-i
             for i, r in enumerate(rho) for j in range(1, r+1)]
    H = Counter(hooks)
    H[1] -= n
    totals = [[0]*(T+1) for _ in range(2)]
    at_two = [Fraction(0), Fraction(0)]

    for a in range(2*m, 3*m+1):
        for c in range(m, 2*m+1):
            gamma = (a, 2*m, c)
            for side in range(2):
                # side 0: [x^b y^b]; side 1: [x^(b+1) y^(b-1)].
                for u in range(2*m, a+1):
                    v = b + side - u
                    if not c <= v <= 2*m:
                        continue
                    f = Counter(dict(psi(rho, gamma)))
                    f.update(dict(psi(gamma, (u, v))))
                    # P_(u,v)(1,q;q^2,q) is q^v times the following ratio.
                    for h in range(u-v):
                        f[2*h+2] += 1
                        f[2*h+1] -= 1
                    shift = n - sum(gamma) + v
                    w = [1] + [0]*(T-shift)
                    apply_factors(w, f)
                    dst = totals[side]
                    for i, coeff in enumerate(w, shift):
                        dst[i] += coeff
                    assert sum(f.values()) == 0
                    at_two[side] += Fraction(
                        (1 << shift)*prod(((1 << j)-1)**e for j,e in f.items() if e > 0),
                        prod(((1 << j)-1)**(-e) for j,e in f.items() if e < 0))

    for v in totals:
        apply_factors(v, H)
    N = [x-y for x, y in zip(*totals)]
    assert N[D+1:] == [0]*4
    N = N[:D+1]
    assert N == N[::-1]
    assert sum(x << d for d,x in enumerate(N)) == (
        prod((1 << h)-1 for h in hooks)*(at_two[0]-at_two[1]))
    if m == 3:
        assert N[:13] == [0]*9 + [1,22,251,1978]
    support = [i for i,x in enumerate(N) if x]
    lo, hi = support[0], support[-1]
    neg = [(d,x) for d,x in enumerate(N) if x < 0]
    print(dict(m=m, D=D, support=(lo,hi), positive=sum(x>0 for x in N),
               zero=N.count(0), negative=len(neg), first_negative=neg[:1],
               increasing_to_middle=all(N[i]<=N[i+1] for i in range(D//2)),
               first_six=N[lo:lo+6], middle=(D//2,N[D//2]),
               leading_subtraction=(totals[0][lo], totals[1][lo])),
          flush=True)

for m in (3, 2, 4, 5, 6, 7, 8):
    test(m)
```
