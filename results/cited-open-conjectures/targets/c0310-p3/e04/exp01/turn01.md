```python
from itertools import combinations
from functools import cache
from math import factorial, prod

B = tuple(range(9))
W = (12, 19, 29, 42, 58)

def degree(J):
    return sum(B) + sum(J)

def moments(t):
    return [prod(h + (n + 1 - h)*t for h in range(1, n + 1))
            for n in range(67)]

def direct(m, J):
    A = [[m[i+j] for j in J] for i in B]
    prev = sign = 1
    for k in range(8):
        if not A[k][k]:
            s = next((i for i in range(k+1, 9) if A[i][k]), None)
            if s is None:
                return 0
            A[k], A[s] = A[s], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k+1, 9):
            x = A[i][k]
            for j in range(k+1, 9):
                A[i][j], rem = divmod(pivot*A[i][j] - x*A[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign*A[8][8]

def interpolate(values):
    # Newton forward differences, then convert falling powers to monomials.
    v = list(values)
    newton = []
    for k in range(len(values)):
        a, rem = divmod(v[0], factorial(k))
        assert rem == 0
        newton.append(a)
        v = [y-x for x, y in zip(v, v[1:])]
    f = [newton[-1]]
    for k in range(len(newton)-2, -1, -1):
        f = ([newton[k] - k*f[0]]
             + [f[i-1] - k*f[i] for i in range(1, len(f))]
             + [f[-1]])
    return f

def endpoint(J):
    return prod(factorial(j) for j in J) * prod(y-x for x, y in combinations(J, 2))

def mul(f, g):
    h = [0]*(len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h

def exact_quotient(num, den):
    work = num.copy()
    quo = []
    for i in range(len(num) - len(den) + 1):
        a, rem = divmod(work[i], den[0])
        assert rem == 0
        quo.append(a)
        for j, b in enumerate(den):
            work[i+j] -= a*b
    assert not any(work)
    return quo

def evaluate(f, t):
    v = 0
    for a in reversed(f):
        v = v*t + a
    return v

single = {(p, q): tuple(j for j in B if j != p) + (q,) for p in B for q in W}
samples = {J: [] for J in (B, *single.values())}
for t in range(1 + max(map(degree, samples))):
    m = moments(t)
    for J, v in samples.items():
        if t <= degree(J):
            v.append(direct(m, J))

polys = {J: interpolate(v) for J, v in samples.items()}
for J, f in polys.items():
    assert f == f[::-1] and f[0] == endpoint(J)
db = polys[B]
assert db[0] == prod(factorial(j)**2 for j in B)
den = mul(db, db)
T = {key: polys[J] for key, J in single.items()}
print("Base and 45 single exchanges recovered; D_B(0) =", db[0], flush=True)

@cache
def two(i, j, a, b):
    u = mul(T[i,a], T[j,b])
    v = mul(T[i,b], T[j,a])
    assert len(u) == len(v)
    return [x-y for x, y in zip(u, v)]

def three(P, Q):
    i, j, k = reversed(P)
    a, b, c = Q
    u = mul(T[i,a], two(j,k,b,c))
    v = mul(T[i,b], two(j,k,a,c))
    w = mul(T[i,c], two(j,k,a,b))
    assert len(u) == len(v) == len(w)
    return exact_quotient([x-y+z for x,y,z in zip(u,v,w)], den)

check = moments(-2)
counts = [0, 0, 0]  # negative, zero, positive
degrees = []
rising = 0
smallest = None
candidate = None
for Q in combinations(W, 3):
    for P in combinations(B, 3):
        J = tuple(j for j in B if j not in P) + Q
        f = three(P, Q)
        S = degree(J)
        assert len(f) == S+1 and f == f[::-1] and f[0] == endpoint(J)
        assert evaluate(f, -2) == direct(check, J)
        degrees.append(S)
        rising += all(f[k] < f[k+1] for k in range(S//2))
        for k, a in enumerate(f):
            counts[1 + (a > 0) - (a < 0)] += 1
            if smallest is None or a < smallest[0]:
                smallest = (a, J, k)
            if a < 0 and candidate is None:
                independent = interpolate([direct(moments(t), J) for t in range(S+1)])
                assert independent == f
                candidate = (B, J, S, k, a)
                print("Verified negative (I,J,S,k,coefficient):", candidate, flush=True)
        if P == (6,7,8) and Q == (12,19,29):
            print("Example J, S, k, [t^k]:", J, S, S//2, f[S//2], flush=True)
    print("Completed Q =", Q, "cumulative sign counts =", counts, flush=True)

assert len(degrees) == 840 and sum(counts) == sum(s+1 for s in degrees)
print("Minors, degree range, total coefficients:", len(degrees), (min(degrees), max(degrees)), sum(counts))
print("Negative, zero, positive:", *counts)
print("Strictly increasing through floor(S/2):", rising)
print("Minimum (coefficient,J,k):", smallest)
print("Candidate:", candidate)
```
