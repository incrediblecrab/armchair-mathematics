```python
from fractions import Fraction as Q
from math import isqrt, prod
import numpy as np
from sympy import factorint, isprime, primerange, sqrt_mod

forced = (11, 17, 23, 29, 41, 47, 191)
free = [q for q in primerange(11, 128) if q not in forced]
chi, trace = {}, {}
for q in sorted(set(free) | set(forced)):
    L = [-1] * q
    L[0] = 0
    for x in range(1, (q + 1) // 2):
        L[x*x % q] = 1
    chi[q] = L
    # Discriminant of the curve equation as a quadratic in y.
    trace[q] = -sum(L[(4*x**3 + 5*x*x - 10*x + 5) % q] for x in range(q))

def F(q, s):
    return Q((q-s)**2, q*(q-trace[q]*s+s*s))

sign = {}
for q in free:
    s = max((-1, 0, 1), key=lambda s: F(q, s))
    assert all(F(q, s) > F(q, u) for u in (-1, 0, 1) if u != s)
    assert s == (1 if trace[q] >= 3 else 0 if trace[q] == 2 else -1)
    sign[q] = s

print("free (q,trace,maximizing sign):", [(q, trace[q], sign[q]) for q in free])
print("fixed seven-prime multiplier:", prod(F(q, -1) for q in forced))

def least_p(Y, m, required, cap=2_000_000_000):
    r = 11 * pow(21*m, -1, 40) % 40
    base = r + 40*((max(191, Y)-r)//40 + 1)
    allowed = {
        q: np.array([chi[q][(-42*m*(base+40*k)) % q] == s for k in range(q)])
        for q, s in required.items()
    }
    # Enumerate the allowed CRT classes in increasing order, retaining
    # every allowed residue, not just one representative sign choice.
    wheel = 11*17*23
    k = np.arange(wheel, dtype=np.int64)
    residues = k[allowed[11][k % 11] & allowed[17][k % 17] & allowed[23][k % 23]]
    offsets = (wheel*np.arange(32, dtype=np.int64)[:, None] + residues).ravel()
    last = (cap-base)//40
    for start in range(0, last+1, 32*wheel):
        k = start + offsets
        k = k[k <= last]
        for q in allowed:
            if q not in (11, 17, 23):
                k = k[allowed[q][k % q]]
        for j in k:
            p = base + 40*int(j)
            if isprime(p):
                return p
    return None

def class_number(t):
    # Reduced (a,2z,c), with -a < 2z <= a and z >= 0 if a=c.
    # The discriminant is fundamental, so all these forms are primitive.
    h = 1  # (1,0,t)
    for a in range(2, isqrt(4*t//3)+1):
        for z in sqrt_mod(-t, a, all_roots=True):
            z = int(z)
            if 2*z > a:
                z -= a
            ac = t + z*z
            h += int(ac > a*a or (ac == a*a and z >= 0))
    return h

def witness(t, w):
    v2u2 = t-25*w*w
    for u in range(isqrt(v2u2//2)+1):
        v = isqrt(v2u2-u*u)
        if u*u+v*v != v2u2:
            continue
        if u % 2 == 0:
            u, v = v, u
        u = u if u % 5 == 1 else -u
        v = v if v % 5 == 1 else -v
        x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
        assert t == 20*(x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2)+2
        return (w, x, y, z)
    raise AssertionError("positive two-square count without a witness")

def exact(t):
    h = class_number(t)
    rf, first = 0, None
    W = isqrt(t)//5
    for w in range(W+1):
        d = factorint(t-25*w*w)
        if any(q % 4 == 3 and e % 2 for q, e in d.items()):
            continue
        rf += (1 if w == 0 else 2)*4*prod(e+1 for q, e in d.items() if q % 4 == 1)
        if first is None:
            first = witness(t, w)
    b = Q(5*rf-12*h, 16)
    R = -4*b/(3*h)
    assert 1-R == Q(5*rf, 12*h)
    if R == 1:
        # Independent check of every obstruction using trial division.
        blockers = []
        primes = list(primerange(2, isqrt(t)+1))
        for w in range(W+1):
            v = t-25*w*w
            for q in primes:
                if q*q > v:
                    break
                e = 0
                while v % q == 0:
                    v //= q
                    e += 1
                if q % 4 == 3 and e % 2:
                    blockers.append((w, q, e))
                    break
            else:
                q = None
            if len(blockers) == w:
                assert v % 4 == 3 and isprime(v)
                blockers.append((w, v, 1))
        print("all blockers (w,q,valuation) for t =", t, blockers)
    return (h, rf, str(b), str(R), str(R*R), first)

cache = {22: exact(22)}
assert cache[22][:5] == (2, 0, "-3/2", "1", "1")
print("control (h,rf,b,R,R²,witness):", cache[22])
print("Y m least_p t free_product | (h,rf,b,R,R²,(least_w,x,y,z))")
for Y in [7] + free:
    qs = [q for q in free if q <= Y]
    m = prod(q for q in qs if sign[q] == 0)
    required = {q: -1 for q in forced}
    required.update({q: sign[q] for q in qs if sign[q]})
    p = least_p(Y, m, required)
    product = prod((F(q, sign[q]) for q in qs), start=Q(1))
    if p is None:
        print(Y, m, "no p <= 2000000000", product, flush=True)
        continue
    t = 42*m*p
    assert t % 80 == 22 and all(chi[q][-t % q] == s for q, s in required.items())
    assert all(chi[q][-t % q] == sign[q] for q in qs)
    if t <= 2_000_000_000 and t not in cache:
        cache[t] = exact(t)
    print(Y, m, p, t, product, "|", cache.get(t, "not yet counted"), flush=True)
```
