```python
from math import comb, factorial, prod

def exact_div(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

def hole_minors(r, t):
    C = [prod(q + (n + 1 - q)*t for q in range(1, n + 1))
         for n in range(2*r)]
    A = [C[i:i+r+1] for i in range(r)]
    prev = 1
    for k in range(r - 1):
        pivot = A[k][k]
        assert pivot != 0, (r, t, k)
        for i in range(k + 1, r):
            u = A[i][k]
            for j in range(k + 1, r + 1):
                A[i][j] = exact_div(pivot*A[i][j] - u*A[k][j], prev)
            A[i][k] = 0
        prev = pivot

    # Last Bareiss pivot is the minor omitting column r. It fixes the
    # scale of the signed cofactor vector in the right nullspace.
    v = [0]*r + [A[-1][r-1]]
    for i in reversed(range(r)):
        v[i] = exact_div(-sum(A[i][j]*v[j] for j in range(i+1, r+1)),
                         A[i][i])
    assert all(sum(C[i+j]*v[j] for j in range(r+1)) == 0 for i in range(r))
    return [(-1)**(r+h)*v[h] for h in range(r+1)]

def interpolate(values, D):
    diff = values
    newton = []
    for k in range(D + 1):
        newton.append(exact_div(diff[0], factorial(k)))
        if k < D:
            diff = [y-x for x, y in zip(diff, diff[1:])]
    assert all(x == diff[0] for x in diff)
    # Convert the falling-factorial expansion to ordinary powers of t.
    p = [newton[D]]
    for k in reversed(range(D)):
        p = ([newton[k] - k*p[0]]
             + [p[j-1] - k*p[j] for j in range(1, len(p))]
             + [p[-1]])
    return p

def evaluate(p, t):
    y = 0
    for c in reversed(p):
        y = y*t + c
    return y

for r in (8, 12, 16):
    samples = [hole_minors(r, t) for t in range(r*r + 1)]
    pos = zero = neg = rising = 0
    smallest = first_negative = None
    for h in range(1, r):
        D = r*r - h
        values = [row[h] for row in samples]
        p = interpolate(values, D)
        endpoint = prod(factorial(j)**2 for j in range(r))*comb(r,h)*factorial(r)//factorial(h)
        assert p[0] == endpoint and p == p[::-1]
        assert all(evaluate(p, t) == y for t, y in enumerate(values))
        rising += all(p[k] < p[k+1] for k in range(D//2))
        for k, c in enumerate(p):
            pos += c > 0
            zero += c == 0
            neg += c < 0
            if smallest is None or c < smallest[0]:
                smallest = (c, h, k)
            if c < 0 and first_negative is None:
                first_negative = (r, h, k, c)
        if r == 8 and h == 4:
            print("Example: r=8 h=4 D=60 k=30 coefficient =", p[30])
    print(f"r={r} minors={r-1} positive={pos} zero={zero} negative={neg} "
          f"strictly_rising_to_midpoint={rising}")
    print("minimum (coefficient,h,k) =", smallest)
    if first_negative is not None:
        print("COUNTEREXAMPLE (r,h,k,coefficient) =", first_negative)
```
