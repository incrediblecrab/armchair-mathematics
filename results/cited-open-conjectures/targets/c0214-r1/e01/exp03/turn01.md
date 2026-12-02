```python
from fractions import Fraction
from math import comb, factorial

def descent_histogram(s, e):
    start = (s + 1, 2, 3, 4)
    length = (s + 6, 2*s + 4 + e, 2*s + 2, 2*s)
    m = sum(length)
    # Pack the histogram in base 2**width. There are at most 4**m row words,
    # so additions cannot carry from one descent bin into the next.
    width = 2*m + 1
    mask = (1 << width) - 1
    layer = {(0, 0, 0, 0): [1, 0, 0, 0]}  # virtual last row 0: no initial descent
    ideals = 1
    for _ in range(m):
        nxt = {}
        for prefix, last in layer.items():
            for r in range(4):
                if prefix[r] == length[r]:
                    continue
                col = start[r] + prefix[r]
                if r and start[r-1] <= col < start[r-1] + length[r-1]:
                    if start[r-1] + prefix[r-1] <= col:
                        continue
                key = prefix[:r] + (prefix[r] + 1,) + prefix[r+1:]
                if key not in nxt:
                    nxt[key] = [0, 0, 0, 0]
                nxt[key][r] += sum(last[:r+1]) + (sum(last[r+1:]) << width)
        layer = nxt
        ideals += len(layer)
    packed = sum(layer[length])
    A = []
    while packed:
        A.append(packed & mask)
        packed >>= width
    assert A[0] == 1 and len(A)-1 == 5*s + 8 + min(e, 0)
    assert m + 1 + A[1] == ideals  # two-label fillings correspond to order ideals
    return m, A, ideals

def scaled_coefficients(m, A):
    # Return coefficients of m! * Omega(t), in ascending degree.
    C = [0] * (m + 1)
    for d, a in enumerate(A):
        p = [1]
        for j in range(-d, m-d):
            p = [j*p[0]] + [x + j*y for x, y in zip(p, p[1:])] + [p[-1]]
        for k, v in enumerate(p):
            C[k] += a*v
    return C

results = {}
npositive = nzero = nnegative = 0
for s in range(3, 11):
    for e in (-1, 0, 1):
        m, A, ideals = descent_histogram(s, e)
        C = scaled_coefficients(m, A)
        den = factorial(m)
        even, odd = (sum(Fraction(A[d], comb(m-1, d)) for d in range(p, len(A), 2))
                     for p in (0, 1))
        linear = (even - odd) / m
        assert linear == Fraction(C[1], den)
        assert C[0] == 0 and sum(C) == den and C[-1] == sum(A)
        assert sum(v << k for k, v in enumerate(C)) == ideals * den
        results[s, e] = linear
        neg = [k for k in range(1, m+1) if C[k] < 0]
        zeros = [k for k in range(1, m+1) if C[k] == 0]
        nnegative += len(neg)
        nzero += len(zeros)
        npositive += m - len(zeros) - len(neg)
        print(f"s={s} e={e:+} m={m} [t]={linear} negative={neg} zero_in_1_to_m={zeros}",
              flush=True)
        if neg:
            print("lambda =", (2*s+6, 2*s+4+e, 2*s+2, 2*s), "mu =", (s,),
                  "A =", A, "negative coefficients =", [(k, Fraction(C[k], den)) for k in neg],
                  flush=True)

print("Positive-degree coefficient totals (+,0,-):", npositive, nzero, nnegative)
print("Smallest linear coefficient:", min((v, key) for key, v in results.items()))
for e in (-1, 0, 1):
    print("e =", e, "signs of successive changes in [t] as s increases:",
          [(results[s+1,e] > results[s,e]) - (results[s+1,e] < results[s,e])
           for s in range(3, 10)])
```
