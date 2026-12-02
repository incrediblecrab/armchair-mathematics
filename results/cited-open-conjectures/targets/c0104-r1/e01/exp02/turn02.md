```python
from math import comb
from sympy import Poly, Rational, symbols, floor

u = symbols("u")  # s - 1
Q = {}
for n in range(1, 42):
    A = {(0, 0): 1}  # (total shape degree, exponent of a)
    for h in range(1, n):
        B = A.copy()
        for (k, p), c in A.items():
            if k < 16:
                for key, w in (((k+1, p+1), h), ((k+1, p), n-h)):
                    B[key] = B.get(key, 0) + w*c
        A = B
    Q[n] = sorted((k, p, c) for (k, p), c in A.items())

def minor(r, s, D):
    dp = [{(0, 0): 1}]
    for mask in range(1, 1 << r):
        i = mask.bit_count() - 1
        H = {}
        for j in range(r):
            if not (mask >> j) & 1:
                continue
            sign = (-1)**((mask >> (j+1)).bit_count())
            E = Q[s+i+j]
            for (k, p), v in dp[mask ^ (1 << j)].items():
                v *= sign
                for l, q, w in E:
                    if k+l > D:
                        break
                    key = (k+l, p+q)
                    H[key] = H.get(key, 0) + v*w
        dp.append({key: v for key, v in H.items() if v})
    return dp[-1]

def newton(values):
    C = []
    while values:
        C.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return C

U = Poly(u, u, domain="QQ")
one = U**0
basis = [one]
for j in range(12):
    basis.append((basis[-1]*(U-j)).mul_ground(Rational(1, j+1)))

print("r d families degrees min_F(1) zeros_at_1 min_nonconstant_difference "
      "negative_differences roots_above_1 families_with_negative_integer")
for r in (3, 4, 5):
    R = comb(r, 2)
    D = R+6
    H = [minor(r, s, D) for s in range(1, 2*D+2)]
    for d in range(R+2, D+1):
        m = 2*(d-R)
        constants, diffs, degrees = [], [], []
        roots = hits = 0
        for p in range(1, d//2+1):
            values = [h.get((d, p), 0) for h in H[:2*d+1]]
            assert values == [h.get((d, d-p), 0) for h in H[:2*d+1]]
            C = newton(values)
            assert not any(C[m+1:])
            C = C[:m+1]
            F = sum((b.mul_ground(c) for b, c in zip(basis, C)), 0*one)
            assert all(F.eval(i) == v for i, v in enumerate(values))
            constants.append(C[0])
            diffs.extend(C[1:])
            degrees.append(F.degree())
            if F.is_zero:
                print("Identically zero:", (r, d, p))
                continue

            intervals = F.intervals(eps=Rational(1, 1000))
            probes = {0}
            for (lo, hi), mult in intervals:
                if lo >= 0 and hi > 0:
                    roots += 1
                elif lo < 0 < hi and F.eval(0) != 0:
                    roots += int(F.count_roots(0, hi))
                # Probe inside and on both sides of each isolator. Between
                # successive roots the sign is constant, including the tail.
                probes.update(range(max(0, int(floor(lo))-1), int(floor(hi))+3))
            bad = next((v for v in sorted(probes) if F.eval(v) < 0), None)
            if bad is not None:
                s = bad+1
                hits += 1
                direct = minor(r, s, d)[d, p] if s+2*r-2 in Q else F.eval(bad)
                assert direct == F.eval(bad)
                print("NEGATIVE: I =", tuple(range(r)), "J =", tuple(range(s, s+r)),
                      "(x,a,b) exponents =", (r*s+2*R-d, p, d-p),
                      "coefficient =", direct, "Newton vector =", C)
            if (r, d, p) in ((3, 5, 1), (3, 9, 1)):
                print("Example:", (r, d, p), "Newton vector =", C,
                      "root isolators in s-1 =", intervals)
        print(r, d, len(constants), sorted(set(degrees)), min(constants),
              constants.count(0), min(diffs), sum(c < 0 for c in diffs),
              roots, hits, flush=True)
```
