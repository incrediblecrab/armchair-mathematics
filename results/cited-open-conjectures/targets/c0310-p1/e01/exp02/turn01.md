```python
from fractions import Fraction
from math import factorial, gcd

R, K = 20, 6

def moment(n):
    # P_{n+1,1}(q,1) modulo q^7, in ascending degree.
    c = [1] + [0] * K
    for h in range(1, n + 1):
        d = n + 1 - h
        for k in range(min(h, K), 0, -1):
            c[k] = d * c[k] + h * c[k - 1]
        c[0] *= d
    assert c[0] == factorial(n)
    return c

def bareiss_entry(p, x, y, z, prev):
    # Solve prev * out = p*x - y*z modulo q^7.
    out = []
    for k in range(K + 1):
        num = sum(p[h] * x[k-h] - y[h] * z[k-h] for h in range(k + 1))
        num -= sum(prev[h] * out[k-h] for h in range(1, k + 1))
        v, rem = divmod(num, prev[0])
        assert rem == 0
        out.append(v)
    return out

H = [Fraction(0)]
for n in range(1, 96 + 2 * R):
    H.append(H[-1] + Fraction(1, n))

for s in (12, 48, 96):
    entries = [moment(s + t) for t in range(2 * R - 1)]
    g = gcd(*(v for c in entries for v in c))
    entries = [[v // g for v in c] for c in entries]
    A = [[entries[i+j] for j in range(R)] for i in range(R)]
    prev = [1] + [0] * K
    constant = 1
    linear_ratio = Fraction(0)
    counts = [[0, 0, 0] for _ in range(K)]  # negative, zero, positive
    weakest = None
    witness = None

    for t in range(R):
        r = t + 1
        p = A[t][t]  # leading determinant after dividing every entry by g
        constant *= factorial(t) * factorial(s + t)
        linear_ratio += (s + 2*t + 1) * H[s+t] - s
        assert p[0] * g**r == constant
        assert p[1] == p[0] * linear_ratio

        if r >= 8:
            for k in range(1, K + 1):
                v = p[k]
                counts[k-1][1 + (v > 0) - (v < 0)] += 1
                if v < 0 and witness is None:
                    witness = (r, s, k, r*(s+r-1)-k, v * g**r)
                if p[k-1] > 0:
                    item = (Fraction(v, p[k-1]), r, k)
                    if weakest is None or item < weakest:
                        weakest = item
            if (s, r) == (12, 8):
                print("s=12 r=8: exact [q^k]F/F(0), k=1..6:",
                      *[str(Fraction(v, p[0])) for v in p[1:]], flush=True)

        for i in range(t + 1, R):
            for j in range(i, R):
                A[i][j] = bareiss_entry(p, A[i][j], A[t][i], A[t][j], prev)
        prev = p

    print("s =", s, "constant and linear checks passed at ranks 1..20")
    print("counts (negative,zero,positive) by k=1..6:", counts)
    if weakest is not None:
        ratio, r, k = weakest
        print("floor of smallest adjacent coefficient ratio:", ratio // 1,
              "at (r,k) =", (r, k))
    print("first negative (r,s,a exponent,b exponent,exact coefficient):",
          witness, flush=True)
```
