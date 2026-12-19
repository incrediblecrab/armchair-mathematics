```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial

def cap(t):
    # Rows: (x,y,v,w), (d,e,f), (g,h), (i), all right-aligned.
    # Given e,f, sum over h>=f: (h-e+1)(t-h) choices for g,h,i.
    pairs = [comb(t-f+1, 2) for f in range(t)]
    triples = [comb(t-f+1, 3) for f in range(t)]
    A = [[0]*t for _ in range(t)]
    for v in range(t):
        tail = 0
        for f in range(t-1, v-1, -1):
            # For fixed v,e, sum over d<=e: C(min(d,v)+2,2) choices for x,y.
            left = comb(v+2, 3)
            step = comb(v+2, 2)
            tail += sum((left + (e-v+1)*step) *
                        ((f-e+1)*pairs[f] + triples[f])
                        for e in range(v, f+1))
            A[v][f] = tail  # Here f is the threshold w on the second-row endpoint.
    return A

def prepend(A):
    t = len(A)
    tail = [0]*t
    out = [None]*t
    total = 0
    for b in reversed(range(t)):
        for v in range(b+1):
            tail[v] += A[v][b]  # Now tail[v] = sum over w>=b.
        count = sum((1+min(b, v))*n for v, n in enumerate(tail))
        out[b] = [0]*b + [count]*(t-b)  # Every c>=b is allowed.
        total += (t-b)*count
    return out, total

def literal_count(m, t):
    lam = list(range(2*m+4, 5, -2)) + [4, 3, 2, 1]
    mu = list(range(2*m+1, 2, -2)) + [0]*4
    lower_cols, dp = (), {(): 1}
    for i in reversed(range(len(lam))):
        cols = tuple(range(i+mu[i], i+lam[i]))
        overlap = [(j, lower_cols.index(c)) for j, c in enumerate(cols)
                   if c in lower_cols]
        dp = {r: sum(n for s, n in dp.items()
                     if all(r[j] <= s[k] for j, k in overlap))
              for r in combinations_with_replacement(range(t), len(cols))}
        lower_cols = cols
    return sum(dp.values())

def scaled_coefficients(values):
    # d! F(t) = sum_k Delta^k F(0) (d!/k!) t(t-1)...(t-k+1).
    d = len(values)-1
    den = factorial(d)
    diffs, basis, coeff = values[:], [1], [0]*(d+1)
    for k in range(d+1):
        weight = diffs[0]*(den//factorial(k))
        for j, x in enumerate(basis):
            coeff[j] += weight*x
        basis = [a-k*b for a, b in zip([0]+basis, basis+[0])]
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    return coeff, den

def evaluate(coeff, t):
    result = 0
    for c in reversed(coeff):
        result = result*t+c
    return result

ms = range(3, 31)
F = {m: [0] for m in ms}
for t in range(1, 101):
    A = cap(t)
    for m in range(1, 31):
        A, n = prepend(A)
        if m >= 3:
            F[m].append(n)
            if t <= 3:
                assert n == literal_count(m, t), (m, t)

positive = zero = negative = 0
linear = []
first = None
for m in ms:
    d = 3*m+10
    coeff, den = scaled_coefficients(F[m][:d+1])
    assert coeff[d] > 0
    assert all(evaluate(coeff, t) == den*n for t, n in enumerate(F[m]))
    assert all(evaluate(coeff, -k) == 0 for k in range(7))
    positive += sum(c > 0 for c in coeff)
    zero += coeff.count(0)
    negative += sum(c < 0 for c in coeff)
    linear.append(Fraction(coeff[1], den))
    if m in (3, 30):
        print(f"m={m}: F(0..3)={F[m][:4]}, [t]F={linear[-1]}")
    if first is None and any(c < 0 for c in coeff):
        j = next(j for j, c in enumerate(coeff) if c < 0)
        first = (m, j, Fraction(coeff[j], den))

print("Coefficient counts (positive, zero, negative):", positive, zero, negative)
print("Successive linear coefficients (increases, ties, decreases):",
      tuple(sum((b > a)-(b < a) == s for a, b in zip(linear, linear[1:]))
            for s in (1, 0, -1)))
if first is None:
    print("No failing parameter for 3 <= m <= 30.")
else:
    m, j, c = first
    print(f"First failure: m={m}, exponent={j}, coefficient={c}")
    print("lambda =", list(range(2*m+4, 5, -2)) + [4, 3, 2, 1])
    print("mu =", list(range(2*m+1, 2, -2)))
    print("F(0),...,F(3m+10) =", F[m][:3*m+11])
```
