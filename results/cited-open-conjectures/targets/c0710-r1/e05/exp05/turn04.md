```python
from math import gcd, isqrt
from itertools import combinations
from collections import Counter
from sympy import primerange, divisors
from sympy.ntheory import sqrt_mod

# Rebuild the high-modulus part of the earlier harvest, rather than
# extrapolating the class-1 scan through 100000. R = number of roots of 1.
primes = tuple(map(int, primerange(5, 5500)))
def extend(q, R, i):
    yield q, R
    for j in range(i, len(primes)):
        p = primes[j]
        Q, r = q*p, 2*R
        if Q > 512*r*r:
            break
        while Q <= 512*r*r:
            yield from extend(Q, r, j+1)
            Q *= p

moduli = {}
for a in range(15):
    A, r2 = 2**a, (1 if a <= 1 else 2 if a == 2 else 4)
    for b in range(9):
        q, R = A*3**b, r2*(2 if b else 1)
        if q <= 512*R*R:
            moduli.update(extend(q, R, 0))

high = sorted(q for q in moduli if q > 100000)
dense = sorted(q for q, R in moduli.items() if q <= 8*R*R)
print("q>100000 with q/R^2<=512: count, maximum, class-1 windows:",
      len(high), max(high), sum(moduli[q] for q in high))
print("all-class q/R^2<=8 harvest: count, maximum:", len(dense), max(dense),
      flush=True)

stats = [Counter(), Counter()]
passed = {}
def harvest(q, xs, bucket):
    st = stats[bucket]
    R = len(xs)
    assert R == moduli[q]
    ys = xs + [xs[j % R] + (1+j//R)*q for j in range(12)]
    gaps = [b-a for a, b in zip(ys, ys[1:])]
    triples = [a*b*(a+b) for a,b in zip(gaps, gaps[1:])]
    st["classes"] += 1
    st["windows"] += R
    for i, x in enumerate(xs):
        w = ys[i+12]-x
        h = gcd(*gaps[i:i+12])
        # Every adjacent-triple Vandermonde is an integer linear combination
        # of Vandermondes based at x. Thus h^3*C divides this gcd T.
        T = gcd(*triples[i:i+11])
        if 57*T < h*w*(w+h):
            continue
        E = tuple((y-x)//h for y in ys[i+1:i+13])
        W = E[-1]
        C = gcd(*(a*b*(b-a) for a,b in combinations(E, 2)))
        assert T % (h**3 * C) == 0
        if W*(W+1) <= 57*C:
            st["pass57"] += 1
            st["pass56"] += int(W*(W+1) <= 56*C)
            passed.setdefault(E, (C, q, x*x % q, x))

for q in high:
    harvest(q, list(map(int, sqrt_mod(1, q, all_roots=True))), 0)
for q in dense:
    classes = {}
    for x in range(1, q+1):
        if gcd(x, q) == 1:
            classes.setdefault(x*x % q, []).append(x)
    for xs in classes.values():
        harvest(q, xs, 1)
print("high class-1 / dense all-class stats:", [dict(s) for s in stats])
print("distinct determinant survivors:", len(passed), flush=True)

span_counts = Counter()
certs = {}
for E, (C, source_q, source_a, first) in passed.items():
    W = E[-1]
    h, t = E[0], E[0]**2 % C
    for e in E[1:]:
        d = gcd(h, e)
        b = pow(e//d, -1, h//d) if h//d > 1 else 0
        t = (((d-b*e)//h)*t + b*e*e) % C
        h = d
        if h == 1:
            break
    assert h == 1 and all(e*(e-t) % C == 0 for e in E)
    for g in map(int, divisors(C)):
        H = 57*g//W
        for v in range(1, (H-1)//W+1):
            if gcd(v, g) != 1:
                continue
            for u in range((-v*t) % g or g, H-v*W+1, g):
                if gcd(u, v) != 1 or gcd(*(e*(u+v*e) for e in E)) != g:
                    continue
                roots = (u,)+tuple(u+2*v*e for e in E)
                G = gcd(*(x*x-u*u for x in roots))
                assert G == 4*v*g
                ix = tuple((x*x-u*u)//G for x in roots)
                S = ix[-1]
                span_counts[S] += 1
                certs.setdefault(S, (G, u*u, roots, ix, (0,)+E, u, v))

print("distinct affine images by exact span:", sorted(span_counts.items()))
print("win (G,a,roots,indices,E,u,v):",
      next((certs[s] for s in sorted(certs) if s <= 56), None))
print("span-57 control:", certs.get(57))
```
