```python
from functools import cache
from fractions import Fraction
from itertools import permutations
from math import comb, gcd

one = (1, 0, 0, 0)

def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e, a*f+b*e, a*g+b*f+c*e, a*h+b*g+c*f+d*e)

@cache
def moment(n):
    a, b, c, d = one
    for h in range(1, n+1):
        u = n+1-h
        a, b, c, d = u*a, u*b+h*a, u*c+h*b, u*d+h*c
    return a, b, c, d

def quotient(x, y):
    q = []
    for k in range(4):
        v = x[k] - sum(y[j]*q[k-j] for j in range(1, k+1))
        z, rem = divmod(v, y[0])
        assert rem == 0
        q.append(z)
    return tuple(q)

def minor(I, J):
    A = [[moment(i+j) for j in J] for i in I]
    scale = 1
    for _ in range(2):
        for i, row in enumerate(A):
            g = gcd(*(c for entry in row for c in entry))
            scale *= g
            A[i] = [tuple(c//g for c in entry) for entry in row]
        A = list(map(list, zip(*A)))
    prev = one
    for k in range(len(I)-1):
        pivot = A[k][k]
        assert pivot[0] > 0
        for i in range(k+1, len(I)):
            for j in range(k+1, len(J)):
                p = mul(pivot, A[i][j])
                q = mul(A[i][k], A[k][j])
                A[i][j] = quotient(tuple(a-b for a, b in zip(p, q)), prev)
        prev = pivot
    return tuple(scale*x for x in A[-1][-1])

def check_four(I, J):
    even, odd = [0]*4, [0]*4
    for p in permutations(range(4)):
        v = one
        for i, j in zip(I, p):
            v = mul(v, moment(i+J[j]))
        inversions = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        dst = odd if inversions % 2 else even
        for k in range(4):
            dst[k] += v[k]
    c = minor(I, J)
    assert c == tuple(a-b for a, b in zip(even, odd))
    print("I,J,D =", I, J, sum(I)+sum(J))
    print("c0,c1,c2,c3 =", c)
    print("even cubic, odd cubic =", even[3], odd[3], flush=True)

check_four((3,4,9,10), (1,2,7,8))
check_four((0,1,2,3), (8,9,16,24))

def relative_margin(I, J, c):
    diag = one
    for i, j in zip(I, J):
        diag = mul(diag, moment(i+j))
    return Fraction(c[3]*diag[0], c[0]*diag[3])

def ppm(x):
    return x.numerator*10**6 // x.denominator

paired = []
for m in range(2, 9):
    groups = [[], []]
    signs = [[0, 0, 0], [0, 0, 0]]
    for L in (6, 7, 11):
        V = tuple(h*L+e for h in range(m) for e in (0, 1))
        I = tuple(v+3 for v in V)
        for s in (0, 1, m*L):
            for g, offsets in enumerate((V, range(2*m))):
                J = tuple(s+1+v for v in offsets)
                c = minor(I, J)
                signs[g][(c[3] > 0)-(c[3] < 0)+1] += 1
                groups[g].append(relative_margin(I, J, c))
                if c[3] <= 0:
                    print("nonpositive cubic:", I, J, sum(I)+sum(J),
                          hex(c[3]), flush=True)
                if (m, L, s, g) == (2, 6, 0, 1):
                    print("starter consecutive control c0..c3:", c)
    paired.extend(zip(*groups))
    block = 36*m - 70*m*(m-1) - 8*comb(m, 3)
    print("m, isolated [t^3]E^m, cubic counts (-,0,+) [separated,control],"
          " floor(10^6 R3/R0) ranges:",
          m, block, signs, [(ppm(min(v)), ppm(max(v))) for v in groups],
          flush=True)

print("paired R3/R0: separated <, =, > control:",
      sum(x < y for x,y in paired), sum(x == y for x,y in paired),
      sum(x > y for x,y in paired))
```
