```python
from array import array
from fractions import Fraction
from math import isqrt, prod
from sympy import isprime, primerange, sqrt_mod

qs = list(primerange(11, 98))
sq = {q: {i*i % q for i in range(1, q)} for q in qs}
a = {q: q - sum((y*y + x*y + y - x**3 - x*x + 3*x - 1) % q == 0
                 for x in range(q) for y in range(q)) for q in qs}

def factor(q, e):
    return Fraction((q-e)**2, q*(q-a[q]*e+e*e))

def sign(q):
    return 1 if a[q] >= 3 else 0 if a[q] == 2 else -1

assert all(factor(q, sign(q)) == max(factor(q, e) for e in (-1, 0, 1))
           for q in qs)

# Independent class-number check on the previous minimum-orbit target:
# reduced [A,2k,C], with 2|k| <= A <= C and AC=t+k^2.
def reduced_h(t):
    h = 0
    for k in range(isqrt(t//3)+1):
        v = t+k*k
        for A in range(max(1, 2*k), isqrt(v)+1):
            if v % A == 0:
                h += 1 if k == 0 or A == 2*k or A*A == v else 2
    return h

h0 = reduced_h(20_019_022)
assert h0 == 1620
print("Independent reduced-form h(-80076088):", h0, flush=True)

def least_p(selected, m, lower):
    p0 = lower+1 + (71*pow(m, -1, 840) - lower-1) % 840
    cond = []
    for q in selected:
        if sign(q):
            ok = bytes(r != 0 and (((-8*m*r) % q in sq[q]) == (sign(q) == 1))
                       for r in range(q))
            cond.append((q, ok))
    front, rest = cond[:4], cond[4:]
    period = prod(q for q, _ in front)
    offsets = [840*k for k in range(period)
               if all(ok[(p0+840*k) % q] for q, ok in front)]
    while True:
        for delta in offsets:
            p = p0+delta
            if all(ok[p % q] for q, ok in rest) and isprime(p):
                return p
        p0 += 840*period

def root_mod(t, q):
    v = t % q
    if not v:
        return 0
    if q % 4 == 3:
        r = pow(v, (q+1)//4, q)
    elif q % 8 == 5:
        r = pow(v, (q+3)//8, q)
        if r*r % q != v:
            r = r*pow(2, (q-1)//4, q) % q
    else:
        r = sqrt_mod(v, q)
        return None if r is None else int(r)
    return r if r*r % q == v else None

def exact_counts(t):
    U = isqrt(t)
    assert U*U < t and t % 4 == 2
    # Strip 2 first. An odd part congruent to 3 mod 4 cannot contribute.
    rem = array('Q', ((t-j*j) >> (j % 2 == 0) for j in range(U+1)))
    ways = array('I', (v % 4 == 1 for v in rem))
    for q in primerange(3, U+1):
        r = root_mod(t, q)
        if r is None:
            continue
        split = q % 4 == 1
        for b in ((r, q-r) if r else (0,)):
            for j in range(b, U+1, q):
                if not ways[j]:
                    continue
                v, e = rem[j]//q, 1
                while v % q == 0:
                    v //= q
                    e += 1
                rem[j] = v
                if split:
                    ways[j] *= e+1
                elif e % 2:
                    ways[j] = 0
    for j, v in enumerate(rem):
        if ways[j] and v != 1:
            assert v % 4 == 1  # prime > U; all inert valuations removed were even
            ways[j] *= 2
    r3 = 4*(2*sum(ways)-ways[0])
    rf = 4*(2*sum(ways[::5])-ways[0])
    assert r3 % 12 == rf % 16 == 0
    h = r3//12
    R = 1-Fraction(5*rf, r3)
    witness = None
    if rf:
        w = next(j//5 for j in range(0, U+1, 5) if ways[j])
        v0 = t-25*w*w
        for u in range(isqrt(v0//2)+1):
            v = isqrt(v0-u*u)
            if u*u+v*v == v0:
                if not u % 2:
                    u, v = v, u
                u = u if u % 5 == 1 else -u
                v = v if v % 5 == 1 else -v
                x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
                assert 20*(x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2)+2 == t
                witness = x, y, z
                break
        assert witness is not None
    return h, rf, rf//16, R, witness

assert exact_counts(20_019_022)[:4] == (h0, 3824, 239, Fraction(4,243))
print("New (q,a_q):", [(q,a[q]) for q in qs if q > 73], flush=True)

targets = {}
prev_m, prev_p = 1891, 14_832_581
for Y in (79, 83, 89, 97):
    selected = [q for q in qs if q <= Y]
    m = prod(q for q in selected if a[q] == 2)
    # When m does not change, the new admissible set is nested in the old one.
    bound = prev_p-1 if prev_m == m else 10_000_001
    p = least_p(selected, m, bound)
    t = 2*m*p
    assert (t//2) % 840 == 71
    assert all((0 if t % q == 0 else 1 if (-4*t) % q in sq[q] else -1)
               == sign(q) for q in selected)
    proxy = prod(factor(q, sign(q)) for q in selected)
    print("Y,m,p,t,isqrt(t),proxy:", Y,m,p,t,isqrt(t),proxy, flush=True)
    targets.setdefault(t, []).append(Y)
    prev_m, prev_p = m, p

for t, cutoffs in targets.items():
    if isqrt(t) <= 6_000_000:
        h, rf, orbits, R, xyz = exact_counts(t)
        print("Y,n,h,rf,rf/16,R,P-witness:", cutoffs,(t-2)//20,h,rf,orbits,
              str(R),xyz, flush=True)
    else:
        print("Exact count deferred:", cutoffs,t, flush=True)
```
