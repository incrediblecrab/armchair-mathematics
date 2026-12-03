```python
from decimal import Decimal as D, getcontext
from math import perm

getcontext().prec = 285
S = 10**260
W = 1 << 940

def log_bounds(a, b):
    # Integer endpoints for W*log(a/b), via 2*atanh((a-b)/(a+b)).
    assert b <= a <= 5*b
    c, e = a-b, a+b
    lo, hi = W*c//e, -(-W*c//e)
    l2, h2 = W*c*c//(e*e), -(-W*c*c//(e*e))
    assert 2*h2 <= W
    L = H = 0
    j = 1
    while hi > 4:
        L += lo//j
        H += -(-hi//j)
        lo, hi = lo*l2//W, -(-hi*h2//W)
        j += 2
    return 2*L, 2*(H+2*hi)

def Lsign(p, q):
    P, Q = p*p, q*q
    a, b = log_bounds(2*(P-Q), P)
    c, e = log_bounds(P, Q)
    x, y = (P-Q)*a-Q*e, (P-Q)*b-Q*c
    return 1 if x > 0 else -1 if y < 0 else 0

R = D("4.25")
for _ in range(10):
    a = (2*(R-1)/R).ln()
    R -= ((R-1)*a-R.ln())/a
alpha = R.sqrt()
z = int(alpha*S)
assert Lsign(z, S) == -1 and Lsign(z+1, S) == 1
print("sqrt(R) enclosure: [z,z+1]/10^260, z =", z)
print("signs certified by integer log bounds:", -1, 1)

lo, ld, hi, hd = z, S, z+1, S
p0, p1, q0, q1 = 0, 1, 1, 0
lowers = []
i = 0
while ld and hd and lo//ld == hi//hd:
    k = lo//ld
    p0, p1, q0, q1 = p1, k*p1+p0, q1, k*q1+q0
    if i % 2 == 0:
        assert p1*S <= z*q1
        lowers.append((i, p1, q1))
    lo, ld, hi, hd = hd, hi%hd, ld, lo%ld
    i += 1
print("certified lower convergents:", len(lowers), "first six:", lowers[:6])
print("last:", lowers[-1])

def cross(m, s, numerator, denominator):
    return denominator*perm(m, s) - numerator*perm(m+s, s)

def direct(p, q, d):
    P, Q = p*p, q*q
    u, v = d*q, d*p
    a = (D(2*(P-Q))/P).ln()
    m = max(v, int(D(u*u)/a + a/6 - D("0.5")))
    def cmp(t):
        return cross(t, u, P, 2*(P-Q))
    h = cmp(m)
    if h < 0:
        while h < 0:
            m += 1
            h = cmp(m)
        if h > 0:
            assert cmp(m-1) < 0
            return "strict bracket", m-1
    elif h > 0:
        while h > 0 and m > v:
            m -= 1
            h = cmp(m)
        if h > 0:
            return "crossing below domain", m
        if h < 0:
            assert cmp(m+1) > 0
            return "strict bracket", m
    assert h == 0
    return ("HIT" if cross(m, v, Q, 2*(P-Q)) == 0 else "second product fails"), m

counts, largest = {}, None
for i, p, q in lowers:
    for d in range(2, 33, 2):
        u, v = d*q, d*p
        if u > 12000:
            break
        outcome, m = direct(p, q, d)
        counts[outcome] = counts.get(outcome, 0)+1
        if outcome != "strict bracket":
            print(outcome, "p,q,d,u,v,m =", p,q,d,u,v,m)
        if largest is None or m > largest[-1]:
            largest = (p,q,d,u,v,m)
print("direct integer product tests: counts =", counts, "largest bracket (p,q,d,u,v,m) =", largest)

# Rank large pairs for the next exact product test. These estimates do not exclude any pair.
a = (2*(R-1)/R).ln()
K = R*(R-1)*a*a/6
ranked = []
for i,p,q in lowers:
    err = R*q*q-p*p
    if err > 0:
        ds = (K/err).sqrt()
        d = max(2, 2*int(ds/2+D("0.5")))
        ranked.append((abs(ds-d), i, p, q, d, ds))
for gap,i,p,q,d,ds in sorted(ranked)[:8]:
    print("scale target: index", i, "q", q, "even d", d, "estimated d*", format(ds, ".9f"))
```
