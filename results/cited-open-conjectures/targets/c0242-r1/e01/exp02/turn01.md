```python
from math import comb, isqrt
from fractions import Fraction
from collections import Counter
from time import monotonic

limit = 32767
start = monotonic()
spf = list(range(limit + 3))
for p in range(2, isqrt(limit + 2) + 1):
    if spf[p] == p:
        for i in range(p*p, limit + 3, p):
            if spf[i] == i:
                spf[i] = p

def factors(x):
    while x > 1:
        p = spf[x]
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        yield p, e

def vp(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

def vfact(x, p):
    e = 0
    while x:
        x //= p
        e += x
    return e

primes = [p for p in range(2, 252) if spf[p] == p]
tabs = {}
for p in primes:
    tab = [1]
    for i in range(1, p):
        tab.append(tab[-1]*i % p)
    tabs[p] = tab

def factunit(x, p):
    u = 1
    while x:
        x, r = divmod(x, p)
        u = u * tabs[p][r] % p
        if x & 1:
            u = -u
    return u % p

def obstruction(a, b, c, n):
    # Cancel n! from the identity and cross-multiply factorial denominators.
    h, k = (n-a)//2, (n-c)//2
    L, R = (c*c-b*b)*c, (b*b-a*a)*a
    for p in primes:
        el, er = vp(L, p), vp(R, p)
        vl = el + vfact(h, p) + vfact(n-h, p)
        vr = er + vfact(k, p) + vfact(n-k, p)
        if vl != vr:
            return ("valuation", p, vl-vr)
        ul = (L//p**el) * factunit(h, p) * factunit(n-h, p) % p
        ur = (R//p**er) * factunit(k, p) * factunit(n-k, p) % p
        if ul != ur:
            return ("unit", p, ul, ur)
    return None

stats = Counter()
excluded = Counter()
bands = Counter()
examples = []
hits = []
unresolved = []
largest_n = None

for a in range(1, limit + 1, 2):
    b, s = a + 2, a + 1
    ab = a*b
    base = 3*s*s + 1
    K = 2*ab*s*s
    w = vp(s, 2)
    # Odd n forces D | K/2. D = c^2-base forces v2(D)=2 for
    # w=1, and v2(D)>=3 otherwise. a,b,s are pairwise coprime.
    odd = [1]
    for x, mult in ((a, 1), (b, 1), (s >> w, 2)):
        for p, e in factors(x):
            old = odd[:]
            power = 1
            for _ in range(e*mult):
                power *= p
                odd.extend(d*power for d in old)
    for z in range(2 if w == 1 else 3, 2*w + 1):
        stats["divisors_after_2_filter"] += len(odd)
        for d in odd:
            D = d << z
            cc = base + D
            c = isqrt(cc)
            if c*c != cc or c <= b or (c-a) % 4:
                continue
            n = ab + K//D
            if n <= 8192 or n < c:
                continue
            assert K % D == 0 and n % 2 == 1
            assert b*(n-a)*(cc-b*b) == a*(n+b)*(cc-a*a)
            obj = (a, b, c, n)
            stats["admissible"] += 1
            bands[a.bit_length()] += 1
            if largest_n is None or n > largest_n[-1]:
                largest_n = obj
            obs = obstruction(*obj)
            if obs:
                excluded[obs[:2]] += 1
                if len(examples) < 6:
                    examples.append((obj, obs))
                continue
            t = (c-a)//2
            if t > 50000:
                unresolved.append(obj)
                continue
            # Exact adjacent-binomial product divided by t! on each side.
            ac = Fraction(c*comb((n-a)//2, t), a*comb((n+c)//2, t))
            bb = Fraction(b*(n-a), a*(n+b))
            m1 = 1-bb+ac
            m3 = a*a-b*b*bb+cc*ac
            if m1 == 0 and m3 == 0:
                hits.append((obj, str(bb), str(ac), str(m1), str(m3),
                             str(2*(-1)**(((n-c)//2)%2)*ac*(cc-a*a)*(cc-b*b))))
            else:
                stats["exact_ratio_rejected"] += 1

print("all odd a through", limit, "elapsed seconds", round(monotonic()-start, 2))
print(dict(stats), "admissible by bit_length(a)", sorted(bands.items()))
print("obstructions", excluded.most_common(), "examples", examples)
print("largest dimension", largest_n)
print("hits (object, A_b/A_a, A_c/A_a, normalized moments 1,3, normalized quintic pairing)", hits)
print("unresolved", unresolved)
```
