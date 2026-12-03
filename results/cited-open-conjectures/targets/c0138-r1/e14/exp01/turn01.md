```python
from bisect import bisect_right
from math import gcd
from time import monotonic
import numpy as np
from sympy import integer_nthroot

FIRST, LAST = 2, 4096
labels = ("coprime_pairs", "mod_q5", "mod_q6", "mod_q7", "mod_q8",
          "full_defect", "k_ge_2", "gcd_pk_1", "strict_wins", "certified")
total = [0] * len(labels)
block = total.copy()
start = monotonic()
print(labels, flush=True)

for q in range(FIRST, LAST + 1):
    q4, q5, q9, q21 = q**4, q**5, q**9, q**21
    lo, hi = q, q*q
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if 4 * mid**12 < q21:
            lo = mid
        else:
            hi = mid
    top = lo
    assert 4 * top**12 < q21 <= 4 * (top + 1)**12

    units = [u for u in range(1, q) if gcd(u, q) == 1]
    rows, tail = divmod(top, q)
    last_take = bisect_right(units, tail)
    c = [0] * len(labels)

    # Columns are coprime classes. The fifth forward difference vanishes mod q^5.
    v = np.array([[pow(u + n*q, 9, q5) for u in units] for n in range(1, 6)],
                 dtype=np.int64)
    diffs = []
    for order in range(5):
        diffs.append(v[0].astype(np.uint64))
        if order < 4:
            v = np.diff(v, axis=0) % q5
    z0, z1, z2, z3, z4 = diffs
    mod = np.uint64(q5)

    for n in range(1, rows + 1):
        take = last_take if n == rows else len(units)
        c[0] += take
        z = z0[:take]
        radius = np.minimum(z, mod - z)
        for i in np.flatnonzero((radius >= 2*q) & (radius < q4)):
            p = n*q + units[i]
            r = int(z[i])
            e = r if 2*r < q5 else r - q5
            A = p**9
            k = (2*A + q9) // (2*q9)
            T = k*q9
            d = A - T
            D = abs(d)
            h, rem = divmod(d - e, q5)
            assert rem == 0 and 2*q <= abs(e) < q4
            c[1] += 1
            if h % q == 0:
                c[2] += 1
                if h % (q*q) == 0:
                    c[3] += 1
                    if h % (q**3) == 0:
                        c[4] += 1
            if not 2*q <= D < q4:
                continue
            assert d == e
            c[5] += 1
            M, P = min(A, T), D*p*k*q
            print("full defect (p,q,k,d,M,P):", (p, q, k, d, M, P), flush=True)
            if k < 2:
                continue
            c[6] += 1
            if gcd(p, k) != 1:
                continue
            c[7] += 1
            if M*M <= P**3:
                continue
            c[8] += 1
            root, perfect = integer_nthroot(k, 9)
            if perfect:
                continue
            # Integer form of |p/q - k^(1/9)| < 1/(2q^2).
            leg = ((2*p*q - 1)**9, k*(2*q*q)**9, (2*p*q + 1)**9)
            assert leg[0] < leg[1] < leg[2]
            c[9] += 1
            print("WITNESS (p,q,k,d,M^2,P^3,floor_root,Legendre):",
                  (p, q, k, d, M*M, P**3, int(root), leg), flush=True)

        if n == rows:
            if take:
                assert int(z[-1]) == pow(n*q + units[take-1], 9, q5)
            break
        # Each sum t < 2*q^5 <= 2^61. Unsigned min(t,t-mod) is t mod q^5:
        # the subtraction wraps to a value larger than t exactly when t < mod.
        z0 += z1; np.minimum(z0, z0 - mod, out=z0)
        z1 += z2; np.minimum(z1, z1 - mod, out=z1)
        z2 += z3; np.minimum(z2, z2 - mod, out=z2)
        z3 += z4; np.minimum(z3, z3 - mod, out=z3)

    if q <= 64:
        direct = [0] * 6
        for p in range(q + 1, top + 1):
            if gcd(p, q) != 1:
                continue
            direct[0] += 1
            for j in range(5, 10):
                m = q**j
                r = pow(p, 9, m)
                direct[j-4] += int(2*q <= min(r, m-r) < q4)
        assert direct == c[:6], (q, direct, c)

    total = [a+b for a, b in zip(total, c)]
    block = [a+b for a, b in zip(block, c)]
    if q % 512 == 0 or q == LAST:
        print("through q =", q, "block =", block, "total =", total,
              "seconds =", round(monotonic()-start, 1), flush=True)
        block = [0] * len(labels)
    if monotonic()-start > 240 and q < LAST:
        print("checkpoint: finished through", q, "total =", total, flush=True)
        break
else:
    print("COMPLETE", FIRST, LAST, dict(zip(labels, total)), flush=True)
```
