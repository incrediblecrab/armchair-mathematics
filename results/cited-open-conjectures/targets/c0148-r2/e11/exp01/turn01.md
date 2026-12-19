```python
from functools import lru_cache
from math import comb, factorial, prod
from time import monotonic

# Cauchy–Binet sums the two conjugated Jacobi–Trudi determinants over kappa'.
# T(a,b) = sum_c h_(a-c)[1-q] h_(b-c)[q-1], with c >= 0.
Z = 1 << 12

def kernel_table(n):
    p = [Z**i for i in range(n + 5)]
    return [[(1-Z)*p[b] + (0 if a > b else Z if a == b
                            else (Z*Z-1)*p[b-a-1])
             for b in range(n+3)] for a in range(n+3)]

def kernel(rows, cols):
    x, y, z = rows
    a, b, c = cols
    return (x[a]*(y[b]*z[c]-y[c]*z[b])
            - x[b]*(y[a]*z[c]-y[c]*z[a])
            + x[c]*(y[a]*z[b]-y[b]*z[a]))

@lru_cache(maxsize=32768)
def sparse(k):
    # Each T entry has coefficient l1 norm <= 4, so det has norm <= 384.
    out = []
    i = 0
    while k:
        skip = ((k & -k).bit_length()-1)//12
        k >>= 12*skip
        i += skip
        d = (k + Z//2) % Z - Z//2
        out.append((i, d))
        k = (k-d) >> 12
        i += 1
    assert sum(abs(d) for _, d in out) <= 384
    return tuple(out)

def epsilon(v, q, p):
    return 1 + (1-q)*sum(p[x+j]-p[j] for j, x in enumerate(v))

def coefficients(value, D, w):
    Q = 1 << w
    slot = w//8
    buf = memoryview(value.to_bytes(slot*(D+1), "little", signed=True))
    carry = 0
    out = []
    for i in range(0, len(buf), slot):
        x = int.from_bytes(buf[i:i+slot], "little") + carry
        carry = int(x >= Q//2)
        out.append(x-carry*Q)
    assert carry == int(value < 0)
    return out

def run(m, w):
    R = (2*m+2, 2*m+1, m)  # rho'
    n, A = sum(R), 4*m+1
    D = A + sum(comb(x, 2) for x in R)
    shapes = [(a, n-a-c, c) for a in range(R[0], n+1)
              for c in range(m, -1, -1) if a >= n-a-c >= c]
    assert shapes[0] == R and shapes[-1] == (n, 0, 0)
    T = kernel_table(n)
    indices = [(a+2, b+1, c) for a, b, c in shapes]
    rows = [tuple(T[i] for i in v) for v in indices]
    pz = [Z**i for i in range(n+4)]
    for v, rr, cc in zip(shapes, rows, indices):
        assert kernel(rr, cc) == epsilon(v, Z, pz)

    Q = 1 << w
    p = [1 << (w*i) for i in range(n+4)]
    bs = []
    for i in range(R[0]):
        length = sum(i < x for x in R)
        for j in range(length):
            bs.append(R[j]-i-(length-1-j))
    assert len(bs) == n and min(bs) > 0
    top = p[A]*prod((p[b]-1)//(Q-1) for b in bs)
    er = epsilon(R, Q, p)
    values = []
    pos = zero = neg = nonzero_shapes = gapped = largest = 0
    candidate = None
    for i, v in enumerate(shapes):
        if i == 0:
            value = top
        else:
            acc = [0]*(n+7)
            for j in range(i):
                if shapes[j][2] < v[2] or not values[j]:
                    continue
                for e, d in sparse(kernel(rows[j], indices[i])):
                    acc[e] += d*values[j]
            num = sum(x << (w*e) for e, x in enumerate(acc) if x)
            den = er-epsilon(v, Q, p)
            assert den != 0
            value, rem = divmod(num, den)
            assert rem == 0, (m, v, "nonexact recurrence division")
        values.append(value)
        coeff = coefficients(value, D, w)
        largest = max(largest, max(map(abs, coeff)))
        if coeff != coeff[::-1]:
            return None  # Retry with wider digits before drawing any conclusion.
        half = coeff[:D//2+1]
        pos += sum(x > 0 for x in half)
        zero += half.count(0)
        neg += sum(x < 0 for x in half)
        support = [d for d, x in enumerate(coeff) if x]
        if support:
            nonzero_shapes += 1
            gapped += int(len(support) != support[-1]-support[0]+1)
        if candidate is None and min(half) < 0:
            d = next(d for d, x in enumerate(half) if x < 0)
            lam = tuple(sum(t < x for x in v) for t in range(v[0]))
            candidate = (m, -1, lam, d, half[d])

    # Exactness certificate, not an assumption that carries are unlikely:
    # each reconstructed recurrence residual vanishes at Q and every one
    # of its coefficients has magnitude < Q. Thus it is identically zero.
    # ||epsilon_R-epsilon_v||_1 <= 12; the top product has norm prod(bs).
    if max((384*len(shapes)+12)*largest, prod(bs)+largest) >= Q:
        return None
    assert pos+zero+neg == len(shapes)*(D//2+1)
    return (m, n, D, len(shapes), nonzero_shapes, pos, zero, neg, gapped,
            (support[0], support[-1]) if support else (), coeff[D//2], candidate)

print("m n D targets nonzero_shapes half_positive half_zero half_negative "
      "gapped_shapes column_support column_center candidate", flush=True)
for m in range(3, 13):
    start = monotonic()
    w = 8*((factorial(5*m+3).bit_length()+55)//8)
    while True:
        try:
            result = run(m, w)
        except OverflowError:
            result = None
        if result is not None:
            break
        w *= 2
    print(*result, "seconds", round(monotonic()-start, 2), flush=True)
    if result[-1] is not None:
        break
```
