```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import factorial, gcd, lcm, prod

N = 10
M = 3 * lcm(*(r // (r & -r) for r in range(1, N + 1)))
threshold = Fraction(89, 325)

# Exponent e denotes zeta^e for a primitive M-th root in characteristic 2.
orbit = {}
for e in range(M):
    if e not in orbit:
        seq = [e]
        x = -2 * e % M
        while x != e:
            seq.append(x)
            x = -2 * x % M
        for x in seq:
            orbit[x] = tuple(seq)  # first entry is the least exponent

cycles = [(r, k) for r in range(1, N + 1) for k in range(3)]
blocks = {}
for r, k in cycles:
    b = r & -r
    roots = [e for e in range(M) if r * e % M == k * (M // 3)]
    reps = sorted({orbit[e][0] for e in roots})
    assert sum(len(orbit[e]) * b for e in reps) == r
    blocks[r, k] = tuple((e, b) for e in reps)

def labelled_partitions(left, start=0):
    if not left:
        yield ()
        return
    for j in range(start, len(cycles)):
        r, k = cycles[j]
        if r > left:
            break
        for tail in labelled_partitions(left - r, j):
            yield ((r, k),) + tail

@cache
def centralizer(form):
    c = 1
    for e, entries in groupby(form, key=lambda pair: pair[0]):
        parts = [b for _, b in entries]
        L = len(orbit[e])
        Q = 2**L
        mult = Counter(parts)
        a = sum(min(s, t) for s in parts for t in parts)
        a -= sum(m * (m + 1) // 2 for m in mult.values())
        c *= Q**a * prod(Q**i - (-1)**(L*i)
                         for m in mult.values() for i in range(1, m + 1))
    return c

certificates = {}
results = {}
print("d | frame degree | determinant-one labelled types | distinct U-classes"
      " | fixed proportion | delta | delta - 89/325")
for d in range(4, N + 1):
    U = 2**(d*(d-1)//2) * prod(2**i - (-1)**i for i in range(1, d+1))
    H = 3**d * factorial(d)  # full monomial frame stabilizer in U
    hits = Counter()
    types = 0
    for p in labelled_partitions(d):
        if sum(k for r, k in p) % 3:
            continue
        types += 1
        form = tuple(sorted(block for cycle in p for block in blocks[cycle]))
        hcent = prod((3*r)**m * factorial(m) for (r, k), m in Counter(p).items())
        assert H % hcent == 0
        hits[form] += H // hcent

    assert sum(hits.values()) == H // 3
    cert = certificates[d] = {form: centralizer(form) for form in hits}
    for form, c in cert.items():
        assert U % c == 0
        assert c * hits[form] % H == 0  # exact number of fixed frames
    S = sum(Fraction(3, c) for c in cert.values())
    delta = results[d] = 1 - S
    G = U // (3 * gcd(3, d))  # PSU order
    assert (delta * G).denominator == 1
    if d == 4:
        assert delta == Fraction(31, 80)
    print(d, U // H, types, len(cert), S, delta, delta - threshold, sep=" | ")
    if delta < threshold:
        print("COUNTEREXAMPLE:", d, "|PSU| =", G, "D =", delta * G,
              "325D - 89|PSU| =", (325*delta - 89)*G)
        print("Certificate: each form is a sorted multiset of "
              "(least orbit exponent modulo M, Jordan block size); M =", M)
        for form, c in sorted(cert.items()):
            print(form, c)

best = min(results, key=results.get)
print("Minimum:", results[best], "at d =", best)
print("Centralizer order : number of distinct hit classes at minimum:",
      sorted(Counter(certificates[best].values()).items()))
```
