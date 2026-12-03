```python
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, prod
import sys

sys.set_int_max_str_digits(0)

def test(L):
    s = L * L
    J = (s, s + 1, s + L, s + L + 2, s + 2*L + 3)
    K = 10 * (s - 1).bit_length()
    need = {j + i for j in J for i in range(5)}
    E = [1] + [0]*K
    entries = {}
    for n in range(1, max(need) + 1):
        E = [n*x + y for x, y in zip(E, [0] + E)]
        if n not in need:
            continue
        c = [0]*(K + 1)
        for m in range(K + 1):
            term = E[m] * (n + 1)**m
            for k in range(m, K + 1):
                c[k] += term
                if k < K:
                    term = -term * (n - k) // (k + 1 - m)
        assert c[0] == factorial(n) and min(c) > 0
        entries[n] = c

    # Cancel only integer factors common to the entire truncated column.
    G = [gcd(*(gcd(*entries[j+i]) for i in range(5))) for j in J]
    A = [[[v // G[b] for v in entries[j+i]] for b, j in enumerate(J)]
         for i in range(5)]

    # Pack coefficients as base-B digits. The bound includes all 5! signs;
    # balanced decoding therefore recovers even negative coefficients exactly.
    bound = factorial(5) * prod(max(sum(A[i][b]) for i in range(5))
                                for b in range(5))
    w = len(str(2*bound))
    B = 10**w
    length = w*(K + 1)
    with localcontext() as ctx:
        ctx.prec = ctx.Emax = 2*length + 10
        ctx.Emin = -ctx.Emax
        def pack(c):
            return Decimal(''.join(str(v).zfill(w) for v in reversed(c)))
        def truncate(x):
            if x.adjusted() < length:
                return x
            return Decimal(format(x.copy_abs(), 'f')[-length:]).copy_sign(x)
        def unpack(x):
            text = format(x.copy_abs(), 'f').zfill(length)
            out, carry = [], 0
            for end in range(length, 0, -w):
                v = int(text[end-w:end]) + carry
                carry = int(2*v > B)
                v -= carry*B
                out.append(-v if x.is_signed() else v)
            return out

        M = [[pack(c) for c in row] for row in A]
        dp = {0: Decimal(1)}
        diag = Decimal(1)
        for i in range(5):
            nxt = {}
            for cols in combinations(range(5), i + 1):
                mask = sum(1 << b for b in cols)
                z = Decimal(0)
                for pos, b in enumerate(cols):
                    term = dp[mask ^ (1 << b)] * M[i][b]
                    z = z - term if (i - pos) % 2 else z + term
                nxt[mask] = truncate(z)
            dp = nxt
            diag = truncate(diag * M[i][i])
        D, Q = unpack(dp[31]), unpack(diag)

    vand = prod(y-x for x, y in combinations(J, 2))
    assert D[0] == vand * prod(factorial(j)//g for j, g in zip(J, G))
    assert Q[0] == prod(factorial(j+i)//G[i] for i, j in enumerate(J))
    assert min(Q) > 0
    best = 9
    for k in range(10, K + 1):
        if D[k]*Q[best] < D[best]*Q[k]:
            best = k
    ratio = Fraction(D[best], Q[best])
    steps = [D[k]*Q[k-1] - D[k-1]*Q[k] for k in range(10, K + 1)]
    print("L,s,J,S,K:", L, s, J, sum(J)+10, K,
          "positive in band:", sum(v > 0 for v in D[9:]), "/", K-8,
          "minimizers:", [k for k in range(9, K+1) if D[k]*Q[best] == D[best]*Q[k]],
          "increasing/decreasing steps:", sum(x > 0 for x in steps), sum(x < 0 for x in steps),
          "floor(10^35 * min ratio):", (10**35 * ratio.numerator)//ratio.denominator,
          flush=True)
    if ratio < 0:
        print("negative coefficient at k =", best, ":", D[best]*prod(G), flush=True)
    return L, best, ratio

results = [test(L) for L in (24, 32, 48)]
for L, k, ratio in results:
    print("exact minimum, L =", L, "k =", k, ":", ratio, flush=True)
```
