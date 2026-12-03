```python
from math import isqrt
from functools import lru_cache
from collections import Counter

S = 1 << 128
S2 = S*S

@lru_cache(maxsize=131072)
def weight(dprod):
    return isqrt(S2 // dprod)  # floor(S/sqrt(dprod))

def choose2(n):
    return n*(n-1)//2

def test(p, q, r, a, b, label, stats, minima):
    A, B = r*a, r*b
    if p == q and (a > b or (r == 1 and a == 1 and b in (1, q))):
        return
    h, j = p-1, q-1
    u, v = h+b, j+a
    if len({d for count, d in ((p-A,h),(A,u),(q-B,j),(B,v)) if count}) == 1:
        return

    ab = a*b
    m = choose2(p) + choose2(q) + r*ab
    terms = ((choose2(p-A), h*h), (choose2(A), u*u), (A*(p-A), h*u),
             (choose2(q-B), j*j), (choose2(B), v*v), (B*(q-B), j*v),
             (r*ab, u*v))
    L = sum(c*weight(d) for c,d in terms if c)
    U = L+m  # L/S <= R < U/S, directly from the edge sum

    # Coefficients of S^4 P(x/S), below its leading coefficient.
    c3 = -(p+q)*S
    c2 = (p*q-ab)*S2
    c1 = ab*(p+q-A-B)*S2*S
    c0 = -ab*(p-A)*(q-B)*S2*S2

    def two_above(y):
        if y < 0:
            return True  # noncomplete graph: lambda_2+1 >= 1
        changes = r-1 if y*y < ab*S2 else 0
        sign = 1
        # All roots are real, so Descartes counts roots strictly above y/S
        # exactly, including multiplicities. Empty cells only pad P with zeros.
        for z in (4*y+c3, (6*y+3*c3)*y+c2,
                  ((4*y+3*c3)*y+2*c2)*y+c1,
                  (((y+c3)*y+c2)*y+c1)*y+c0):
            if z:
                new = 1 if z > 0 else -1
                changes += new != sign
                sign = new
        return changes >= 2

    key = (label, "equal" if p == q else "unequal", "single" if r == 1 else "repeat")
    tup = (p,q,r,a,b)
    if two_above(U):
        print("COUNTEREXAMPLE", tup, "R upper numerator/denominator", U, S,
              "edge groups (count,degree product)", terms, flush=True)
        raise SystemExit
    if two_above(L-1):
        stats[key+("unresolved",)] += 1
        if stats[key+("unresolved",)] <= 2:
            print("UNRESOLVED", tup)
        return
    stats[key+("strictly positive",)] += 1

    old = minima.get(key)
    if old is not None and not two_above(L-old[1]-1):
        return  # This tuple cannot improve even the previous upper bound.
    lo, hi = 0, (p+q)*S
    while hi-lo > 1:
        mid = (lo+hi)//2
        if two_above(mid):
            lo = mid
        else:
            hi = mid
    lower, upper = L-hi, U-lo
    if old is None:
        minima[key] = (lower, upper, tup)
    else:
        minima[key] = (min(lower,old[0]), min(upper,old[1]),
                       tup if upper < old[1] else old[2])

stats, minima = Counter(), {}
for q in range(1,49):
    for p in range(1,q+1):
        for r in range(1,p+1):
            for a in range(1,p//r+1):
                for b in range(a if p == q else 1,q//r+1):
                    test(p,q,r,a,b,"q<=48",stats,minima)

def samples(t):
    return sorted({x for x in (1,2,3,t//8,t//4,t//2,t-1,t) if 1 <= x <= t})

for e in range(6,21):
    p = 2**e
    for q in (p,p+1,p+p//16,3*p//2,2*p,4*p):
        for r in sorted({1,2,3,7,isqrt(p),p//2,p}):
            for a in samples(p//r):
                for b in samples(q//r):
                    test(p,q,r,a,b,"scale grid",stats,minima)

for key in sorted(minima):
    l,u,tup = minima[key]
    D = 10**12
    print(key, "strict",stats[key+("strictly positive",)],
          "unresolved",stats[key+("unresolved",)],
          "minimum gap bracket / 10^12:", (l*D//S,-(-u*D//S)),
          "upper-bound witness (p,q,r,a,b):",tup)
```
