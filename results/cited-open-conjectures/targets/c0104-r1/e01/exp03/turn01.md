```python
from functools import cache
from itertools import permutations, zip_longest
from math import comb

# Pack powers of a in balanced base B; keep b as a polynomial variable.
# n <= 31 and S <= 75, so every final coefficient has absolute value
# at most 24 * 32**75, by evaluating the unsigned permutation sum at (1,1,1).
bits = 384
B = 1 << bits
assert 2 * 24 * 32**75 < B

def mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, c in enumerate(f):
        for j, d in enumerate(g):
            out[i+j] += c*d
    return out

def combine(f, g, sign):
    return [c + sign*d for c, d in zip_longest(f, g, fillvalue=0)]

Q = [[1]]
for n in range(1, 32):
    f = [1]
    for h in range(1, n):
        f = mul(f, [1 + h*B, n-h])
    Q.append(f)

@cache
def K(i, j):
    return combine(Q[i+j], mul(Q[i], Q[j]), -1)

def det2(a, b, c, d):
    return combine(mul(a, d), mul(b, c), -1)

def centered_det(I, J):
    (a,b,c), (d,e,f), (g,h,k) = [[K(i,j) for j in J[1:]] for i in I[1:]]
    first = mul(a, det2(e,f,h,k))
    second = mul(b, det2(d,f,g,k))
    third = mul(c, det2(d,e,g,h))
    return combine(combine(first, second, -1), third, 1)

def direct(u, v, p, q):
    # Independent 4-by-4 Leibniz expansion using (8.1), with no packing.
    # Track x and a explicitly; homogeneity forces the remaining b-degree.
    I, J = (0,1,u,u+1), (0,v,v+1,v+2)
    k = sum(I) + sum(J) - p - q
    total = 0
    for cols in permutations(J):
        ns = [i+j for i,j in zip(I, cols)]
        t = k - sum(n > 0 for n in ns)  # remove the mandatory x factors
        if t < 0:
            continue
        f = [[0]*(p+1) for _ in range(t+1)]
        f[0][0] = 1
        for n in ns:
            for h in range(1, n):
                for i in range(t, -1, -1):
                    for j in range(p, -1, -1):
                        f[i][j] = ((n-h)*f[i][j]
                                   + (f[i-1][j] if i else 0)
                                   + (h*f[i][j-1] if j else 0))
        inversions = sum(c > d for i,c in enumerate(cols) for d in cols[i+1:])
        total += (-1)**inversions * f[t][p]
    return total

def scan():
    tested = zeros = minors = 0
    minimum = None
    samples = []
    for u in range(3, 15):
        for v in range(3, 15):
            I, J = (0,1,u,u+1), (0,v,v+1,v+2)
            S = sum(I) + sum(J)
            assert S == 2*u + 3*v + 5
            m = (S+5)//6
            D = centered_det(I, J)
            count = 0
            for q in range(m, S-2*m+1):
                row = D[q] if q < len(D) else 0
                for p in range(S-m-q+1):
                    c = row & (B-1)
                    if c >= B//2:
                        c -= B
                    row = (row-c) >> bits
                    if p < m:
                        continue
                    count += 1
                    record = (c, u, v, p, q, S-p-q)
                    if c < 0:
                        verified = direct(u, v, p, q)
                        assert verified == c
                        print("NEGATIVE (coefficient,u,v,p,q,x_degree):", record)
                        print("direct 4x4 coefficient:", verified)
                        return
                    zeros += (c == 0)
                    if minimum is None or record < minimum:
                        minimum = record
                    if (u,v) in ((3,3),(14,14)) and p == q == m:
                        samples.append(record)
            assert count == comb(S-3*m+2, 2)
            tested += count
            minors += 1
    c,u,v,p,q,k = minimum
    assert direct(u,v,p,q) == c
    print("minors, coefficients, positive, zero, negative:",
          minors, tested, tested-zeros, zeros, 0)
    print("minimum (coefficient,u,v,p,q,x_degree), verified directly:", minimum)
    print("corner-case samples in the same format:", samples)

scan()
```
