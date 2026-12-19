```python
from math import isqrt, prod
from fractions import Fraction
from sympy import primerange, isprime, factorint
from sympy.ntheory.modular import crt

def P(x, y, z):
    return x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2

def witness(t, w):
    m = t - 25*w*w
    for u in range(1, isqrt(m)+1, 2):
        v = isqrt(m-u*u)
        if u*u + v*v != m:
            continue
        a = u if u % 5 == 1 else -u
        b = v if v % 5 == 1 else -v
        x, y, z = (a-1)//10, (b+5*w-1)//10, (b-5*w-1)//10
        assert (10*x+1, 5*(y+z)+1, y-z) == (a, b, w)
        assert 20*P(x,y,z)+2 == t
        return x, y, z
    raise AssertionError("positive divisor sum without a witness")

for Y in (7, 11, 19, 23, 31, 43, 47, 59, 67, 71):
    Q = [int(q) for q in primerange(3, Y+1) if q % 4 == 3]
    a, M = map(int, crt([40]+Q, [31]+[(q+1)//2 for q in Q]))
    lo = max(10_000_001, Y)
    p = a + ((lo-a)//M + 1)*M
    skipped = 0
    while not isprime(p):
        p += M
        skipped += 1
    assert p < 2**64 and p > lo and p % 40 == 31 and all(2*p % q == 1 for q in Q)
    t, n = 2*p, (p-1)//10
    W = isqrt(t)//5
    print("TARGET", dict(Y=Y, p=p, n=n, W=W, composite_predecessors=skipped), flush=True)
    if W > 100_000:
        continue

    blocker = [0]*(W+1)
    for q in Q:
        r = pow(5, -1, q)
        for root in (r, q-r):
            for w in range(root, W+1, q):
                if blocker[w]:
                    continue
                m = t-25*w*w
                assert m % q == 0
                e = 0
                while m % q == 0:
                    m //= q
                    e += 1
                if e % 2:
                    blocker[w] = q
    local = blocker.count(0)
    density = prod(Fraction(q-1, q+1) for q in Q)
    rf, good, first = 0, 0, None
    for w in range(W+1):
        if blocker[w]:
            continue
        m = t-25*w*w
        fac = factorint(m)
        assert prod(q**e for q,e in fac.items()) == m
        bad = min((int(q) for q,e in fac.items() if q % 4 == 3 and e % 2), default=0)
        if bad:
            blocker[w] = bad
            continue
        divsum = prod(e+1 for q,e in fac.items() if q % 4 == 1)
        rf += 4*(1 if w == 0 else 2)*divsum
        good += 1
        if first is None:
            first = (w, witness(t,w))
    assert good == blocker.count(0) and rf % 16 == 0
    print("EXACT", dict(Y=Y, interval_size=W+1, local_survivors=local,
          natural_density=str(density), final_survivors=good, rf=rf,
          least_w_and_P_triple=first), flush=True)
    if not good:
        print("OMISSION: n =", n, "; obstructing primes in w order =", blocker, flush=True)
```
