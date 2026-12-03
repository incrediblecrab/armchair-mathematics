```python
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import lru_cache
from math import comb

# Certify the continued-fraction digits using rational bounds on theta.
getcontext().prec = 80

@lru_cache(None)
def log_bounds(k):
    x = Decimal(k).ln()  # correctly rounded
    return Fraction(x.next_minus()), Fraction(x.next_plus())

def shape_sign(t):
    A, B = (t*t).as_integer_ratio()
    # B*L(A/B) = (A-B)*log(2*(A-B)) + B*log(B) - A*log(A).
    x, X = log_bounds(2*(A-B))
    y, Y = log_bounds(B)
    z, Z = log_bounds(A)
    if (A-B)*x + B*y - A*Z > 0:
        return 1
    assert (A-B)*X + B*Y - A*z < 0
    return -1

lo, hi = Fraction(2), Fraction(17, 8)
assert shape_sign(lo) == -1 and shape_sign(hi) == 1
for _ in range(48):
    mid = (lo + hi)/2
    if shape_sign(mid) < 0:
        lo = mid
    else:
        hi = mid
print("certified theta bracket:", lo, hi)

def digits(t):
    p, q = t.as_integer_ratio()
    while q:
        a, r = divmod(p, q)
        yield a
        p, q = q, r

U = 1023
p0, p1, q0, q1 = 0, 1, 1, 0
lower = []
for a, b in zip(digits(lo), digits(hi)):
    assert a == b
    p0, p1 = p1, a*p1 + p0
    q0, q1 = q1, a*q1 + q0
    if q1 > U:
        break
    if Fraction(p1, q1) < lo:
        lower.append((p1, q1))
    else:
        assert Fraction(p1, q1) > hi
assert q1 > U
print("all lower convergents with Q <=", U, ":", lower)

def cross(m, s, num, den):
    # The paper's product is comb(m,s)/comb(m+s,s); s! cancels.
    return den*comb(m, s) - num*comb(m+s, s)

def first_crossing(u, v):
    num, den = v*v, 2*(v*v-u*u)
    assert 0 < num < den
    left, right = v-1, v
    while cross(right, u, num, den) < 0:
        left, right = right, 2*right
    while right-left > 1:
        mid = (left+right)//2
        if cross(mid, u, num, den) < 0:
            left = mid
        else:
            right = mid
    val = cross(right, u, num, den)
    assert val >= 0 and (right == v or cross(right-1, u, num, den) < 0)
    return right, val == 0

def certificate(m, u, v):
    n = 2*m
    support = (m-v, m-u, m, m+u, m+v)
    moments = [sum((-1)**k*comb(n,k)*k**j for k in support) for j in range(5)]
    return dict(n=n, support=support, nonconstant=len(support)<n+1, moments=moments)

for P, Q in lower:
    if P % 2 or not Q % 2:
        print("parity exclusion:", P, Q)
        continue
    count, inner_hits, both, largest_m = 0, [], [], 0
    for d in range(1, U//Q+1, 2):
        u, v = d*Q, d*P
        m, equal = first_crossing(u, v)
        count += 1
        largest_m = max(largest_m, m)
        if equal:
            inner_hits.append((d, m))
            if cross(m, v, u*u, 2*(v*v-u*u)) == 0:
                both.append(certificate(m, u, v))
    print("P,Q:", P, Q, "multipliers:", count, "max crossing m:", largest_m,
          "inner equalities (d,m):", inner_hits, "double equalities:", both)

# All-size obstruction for the SAME five weights: if m >= 3v, the
# Sylvester-Schur theorem supplies a prime > 2v among m-v+1,...,m+v.
# It divides only one term, whereas all prime factors of the required
# outer ratio u^2/[2(v-u)(v+u)] are <= 2v. Thus only m < 3v remains.
# There the last v/2 factors bound the outer product by (5/7)^(v/2).
# The next two integer checks establish (5/7)^(v/2) < 1/(2v^2)
# at v=64 and inductively thereafter, since (v+2)/v decreases.
print("tail base margin:", 7**32 - 2*64**2*5**32)
print("tail induction margin at 64:", 7*64**2 - 5*66**2)
assert 7**32 > 2*64**2*5**32 and 7*64**2 > 5*66**2

triples, outer_hits, both = 0, [], []
for v in range(2, 64, 2):
    for m in range(v, 3*v):
        N, D = comb(m, v), comb(m+v, v)
        for u in range(1, v, 2):
            triples += 1
            if 2*(v*v-u*u)*N == u*u*D:
                outer_hits.append((m,u,v))
                if cross(m, u, v*v, 2*(v*v-u*u)) == 0:
                    both.append(certificate(m, u, v))
print("remaining finite triples:", triples, "outer equalities (m,u,v):", outer_hits)
print("all simultaneous equalities in finite remainder:", both)
```
