```python
from itertools import accumulate
from math import factorial, sqrt
from time import monotonic

N = 450
start = monotonic()
C = [[1]]
for i in range(1, N + 1):
    row = C[-1]
    C.append([1] + [a+b for a, b in zip(row, row[1:])] + [1])

def gammas():
    T, c = [None, [1]], [0, 1]
    for n in range(2, N + 1):
        c = [0] + [c[k-1] + (n-1)*c[k] for k in range(1, n)] + [1]
        h, diff = [0]*(n-1), [0]*n
        for k in range(1, n):
            d, w = n-k, c[k]
            for i, a in enumerate(T[k]):
                v = w*a
                h[i] += v
                diff[i+1] += v
                diff[i+d] -= v
        tn = list(accumulate(diff))
        assert tn.pop() == 0
        T.append(tn)
        h = [a+b for a, b in zip(h, tn)]
        D = n-2
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for j in range(D//2 + 1):
            g.append(h[j] - sum(a*C[D-2*i][j-i] for i, a in enumerate(g)))
        yield n, g

# Increasing u in [0,2] parametrizes t from 0 to -infinity:
# t=-u up to u=1, then t=-1/(2-u). All finite probes are exact dyadics
# or their reciprocals. Floats select probes; they never evaluate G.
def sign_oracle(g):
    d = len(g)-1
    forward = (g[-1], g[-2::-1], 1)
    reverse = (g[0], g[1:], (-1)**d)
    cache = {0.: 1, 2.: (-1)**d}
    def sign(u):
        if u in cache:
            return cache[u]
        if u <= 1:
            z, (lead, rest, orient) = u, forward
        else:
            z, (lead, rest, orient) = 2.-u, reverse
        a, b = z.as_integer_ratio()
        bits = b.bit_length()-1
        v = lead
        for coeff in rest:
            v = coeff - ((a*v) >> bits)
        # Each rounding costs <1 in absolute value, and z <= 1,
        # so the error after d steps is <=d. Resolve ties exactly.
        if abs(v) <= d:
            v = lead
            for j, coeff in enumerate(rest, 1):
                v = (coeff << (j*bits)) - a*v
        cache[u] = orient*((v > 0) - (v < 0))
        return cache[u]
    return sign

def brackets(points, sign):
    samples = [(u, sign(u)) for u in sorted(set(points))]
    samples = [(u, s) for u, s in samples if s]
    return [(u, v, s) for (u,s), (v,t) in zip(samples, samples[1:]) if s != t]

def split_point(a, b):
    if 0 < a and 16*a < b <= 1:
        return sqrt(a)*sqrt(b)
    if 1 <= a < b < 2 and 16*(2-b) < 2-a:
        return 2.-sqrt(2-a)*sqrt(2-b)
    return (a+b)/2

previous = []
last, total, refinements = 8, 0, 0
for n, g in gammas():
    d = len(g)-1
    assert min(g) > 0
    if not d:
        continue
    if n == 9:
        assert g == [40320, 2055688, 10985234, 7418160]
    sign = sign_oracle(g)
    points = [0.] + previous + [2.]
    intervals = brackets(points, sign)
    for _ in range(5):
        if len(intervals) == d:
            break
        refinements += 1
        points = sorted(set(points + [split_point(a,b) for a,b in zip(points,points[1:])]))
        intervals = brackets(points, sign)
    if len(intervals) != d:
        print("UNRESOLVED (not a counterexample): n, degree, certified sign changes:",
              n, d, len(intervals), flush=True)
        break

    # d disjoint sign changes for degree d certify d simple negative roots.
    # Refine only to supply convenient probes for the next n.
    previous = []
    for a,b,s in intervals:
        for _ in range(7):
            m = (a+b)/2
            sm = sign(m)
            if sm == 0:
                a = b = m
                break
            if sm == s:
                a = m
            else:
                b = m
        previous.append((a+b)/2)
    if n >= 9:
        last, total = n, total+d
    if n % 50 == 0:
        print("certified through", n, "gamma degree / negative roots", (d,d),
              "seconds", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 240:
        break
print("certified range:", (9,last), "cases:", last-8, "total distinct gamma roots counted:",
      total, "extra mesh refinement rounds:", refinements, flush=True)
```
