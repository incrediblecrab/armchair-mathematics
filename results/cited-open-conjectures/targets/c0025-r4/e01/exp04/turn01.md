```python
from math import factorial, comb
from fractions import Fraction
from collections import defaultdict
from time import monotonic

N = 128
F = [factorial(i) for i in range(N + 1)]
bound = Fraction(89, 325)
start = monotonic()

def screen(k):
    # (s, mask): parity counts on s labels, using only processed lengths.
    states = {(0, 1): (1, 0)}
    for j in range(1, k):
        nxt = {}
        # After length j, any further short cycle adds at least j+1.
        keep = (1 << (k - j)) - 1
        coeff = []
        z = 1
        for r in range(N // j + 1):
            t = r * j
            coeff.append([F[s+t] // (F[s] * z) for s in range(N-t+1)])
            z *= j * (r + 1)
        for (s, mask), (e, o) in states.items():
            b = mask
            for r in range((N - s) // j + 1):
                if b & (1 << k):
                    break
                key = (s + r*j, b & keep)
                a, c = nxt.get(key, (0, 0))
                w = coeff[r][s]
                nxt[key] = (a + w*e, c + w*o)
                b = (b | (b << j)) & ((1 << (k+1)) - 1)
                if j % 2 == 0:
                    e, o = o, e
        states = nxt

    # A k-cycle itself fixes a k-set. The remaining cycles must be > k.
    long = [(1, 0)] + [(0, 0)] * N
    for m in range(k+1, N+1):
        e, o = long[m-1]
        a, b = long[m-k-1]
        if k % 2:
            a, b = b, a
        w = F[m-1] // F[m-k-1]
        long[m] = ((m-1)*o + w*a, (m-1)*e + w*b)

    short = defaultdict(lambda: [0, 0])
    for (s, mask), (e, o) in states.items():
        short[s][0] += e
        short[s][1] += o
    ans = {}
    for n in range(max(5, 325*k//89 + 1), N+1):
        d = sum(comb(n,s) * (e*long[n-s][0] + o*long[n-s][1])
                for s, (e,o) in short.items() if s <= n)
        ans[n] = Fraction(2*d, F[n])
    return ans

def direct(n, k):
    terms = []
    def visit(rem, j, mask, parity, z):
        if not rem:
            if parity == 0 and not (mask & (1 << k)):
                terms.append(F[n] // z)
            return
        if j > rem:
            return
        b, p, w = mask, parity, z
        for r in range(rem//j + 1):
            visit(rem-r*j, j+1, b, p, w)
            b |= b << j
            p ^= (j-1) % 2
            w *= j*(r+1)
    visit(n, 1, 1, 0, 1)
    return Fraction(2*sum(terms), F[n])

records = []
for k in range(2, (89*N-1)//325 + 1):
    ans = screen(k)
    for n, q in ans.items():
        if n <= 20:
            assert q == direct(n,k), (n,k,q)
        if (n,k) == (9,2):
            assert q == Fraction(2789,6480)
            print("control", n, k, q)
        records.append((q,n,k))
        if q < bound:
            print("COUNTEREXAMPLE", n,k,q,325*q.numerator-89*q.denominator,
                  flush=True)
            raise SystemExit
    v, n = min((v,n) for n,v in ans.items())
    print("k", k, "tested", len(ans), "min at n", n,
          "min (approx)", round(float(v),8),
          "at N (approx)", round(float(ans[N]),8), flush=True)
    if monotonic()-start > 210:
        break

print("complete rectangle cut by 325k<89n: n<= ", N, "k<= ", k,
      "pairs", len(records))
for label, sub in [("all", records),
                   ("even n", [r for r in records if r[1]%2 == 0]),
                   ("odd n", [r for r in records if r[1]%2])]:
    q,n,k0 = min(sub)
    print(label, "minimum", n,k0,q, "gap", q-bound,
          "comparison", 325*q.numerator-89*q.denominator)
```
