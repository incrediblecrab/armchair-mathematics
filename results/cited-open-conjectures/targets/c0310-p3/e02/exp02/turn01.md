```python
from math import factorial, prod
from itertools import combinations
from sympy import Matrix

def moments(r, t):
    return [prod(h + (n + 1 - h)*t for h in range(1, n + 1))
            for n in range(2*r + 1)]

def exact_div(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q

def evaluate(r, t, pairs):
    f = moments(r, t)
    M = [f[i:i+r+2] for i in range(r)]
    prev = 1
    for k in range(r-1):
        pivot = M[k][k]
        assert pivot != 0
        for i in range(k+1, r):
            m = M[i][k]
            for j in range(k+1, r+2):
                M[i][j] = exact_div(pivot*M[i][j] - m*M[k][j], prev)
        prev = pivot
    det = M[-1][r-1]
    assert det != 0

    # Y = det(A) X, with both right-hand sides solved together.
    Y = [[0, 0] for _ in range(r)]
    for i in reversed(range(r)):
        for b in range(2):
            v = det*M[i][r+b] - sum(M[i][j]*Y[j][b] for j in range(i+1, r))
            Y[i][b] = exact_div(v, M[i][i])
    return { (p,q): (-1)**(p+q+1) * exact_div(
                 Y[p][0]*Y[q][1] - Y[p][1]*Y[q][0], det)
             for p,q in pairs }

def interpolate(values):
    diffs = list(values)
    newton = []
    for j in range(len(values)):
        newton.append(exact_div(diffs[0], factorial(j)))
        diffs = [b-a for a,b in zip(diffs, diffs[1:])]
    c = [newton[-1]]
    for j in reversed(range(len(newton)-1)):
        c = ([newton[j] - j*c[0]]
             + [a-j*b for a,b in zip(c, c[1:])]
             + [c[-1]])
    return c

def horner(c, t):
    v = 0
    for a in reversed(c):
        v = t*v + a
    return v

total = [0, 0, 0, 0]
first_negative = None
for r in (6, 8, 10, 12):
    pairs = [(p,q) for p,q in combinations(range(1, r-1), 2) if q >= p+2]
    bound = r*r + r + 1
    samples = [evaluate(r, t, pairs) for t in range(bound+1)]
    fcheck = moments(r, -2)
    ncoeff = nzero = nneg = increasing = 0
    smallest = None
    degrees = []
    for p,q in pairs:
        J = [j for j in range(r+2) if j not in (p,q)]
        S = sum(range(r)) + sum(J)
        assert S == bound-p-q
        degrees.append(S)
        c = interpolate([v[p,q] for v in samples[:S+1]])
        assert all(horner(c,t) == samples[t][p,q] for t in range(S+1, bound+1))
        assert c == c[::-1]
        assert c[0] == prod(factorial(j) for j in J)*prod(b-a for a,b in combinations(J,2))
        direct = Matrix([[fcheck[i+j] for j in J] for i in range(r)]).det(method="domain-ge")
        assert horner(c, -2) == direct

        ncoeff += len(c)
        nzero += c.count(0)
        nneg += sum(v < 0 for v in c)
        increasing += all(c[k] < c[k+1] for k in range(S//2))
        candidate = (min(c), p, q, c.index(min(c)))
        smallest = candidate if smallest is None else min(smallest, candidate)
        if min(c) < 0 and first_negative is None:
            k = next(k for k,v in enumerate(c) if v < 0)
            first_negative = (r, p, q, k, c[k], J)
        if (r,p,q) == (6,1,3):
            print("Example: r,p,q,J,S,k,coefficient =", r,p,q,J,S,S//2,c[S//2])
    print("r, minors, degrees, coefficients, zeros, negatives, strictly rising to midpoint, min(value,p,q,k):",
          r, len(pairs), (min(degrees),max(degrees)), ncoeff, nzero, nneg, increasing, smallest)
    for i,v in enumerate((len(pairs), ncoeff, nzero, nneg)):
        total[i] += v
assert total[0] == 70
print("TOTAL minors, coefficients, zeros, negatives:", *total)
print("First negative certificate (r,p,q,k,value,J):", first_negative)
```
