```python
from collections import Counter
from itertools import combinations
from math import comb
from random import Random
from sympy import factorint, n_order

def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a

def quotient(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        k = a.bit_length() - b.bit_length()
        q |= 1 << k
        a ^= b << k
    assert a == 0
    return q

def root_factor(n, m, primes):
    # Isolate the primitive n-th roots, then split by binary traces.
    f = (1 << n) | 1
    for p in primes:
        f = quotient(f, gcd(f, (1 << (n//p)) | 1))
    seen = set()
    for a in range(1, n):
        if f.bit_length() == m+1:
            break
        if a in seen:
            continue
        b, tr = a, 0
        for _ in range(m):
            seen.add(b)
            tr ^= 1 << b
            b = (2*b) % n
        h = gcd(f, tr)
        if h != 1 and h != f:
            f = min(h, quotient(f, h))
    assert f.bit_length() == m+1
    return f

def run(n, m, primes):
    p = min(primes)
    if m == n-1:
        # The n lifted generators are a basis: their only base relation
        # has weight n, which is odd. Hence R_i=i and the diameter wins.
        return "cube", None
    if p == 3:
        return "DR implies d<=3", None

    # (0,1) has an orbit-transitive neighborhood, all at the preceding
    # distance. Thus, if DR, its distance is d, bounded by any odd relation.
    # All character weights on H are even since sum(H)=0. Thus the spectra
    # with parity character + and - are disjoint (opposite residues mod 4).
    # The parity flip is consequently a polynomial in adjacency. In a DR
    # graph it is constant on each distance relation, so shell d is a
    # singleton. Extending geodesics gives distances i and d-i to the two
    # lifts of each field element. Therefore a base ball of radius (d-1)/2
    # covers the field and has size at most sum_{j<=radius} binom(n,j).
    radius, term, ball = 0, 1, 1
    while ball < (1 << m):
        radius += 1
        term = term*(n-radius+1)//radius
        ball += term
    lower = 2*radius+1
    if lower > p:
        return "prime-subgroup relation vs volume", (p, lower)

    f = root_factor(n, m, primes)
    H, x = [], 1
    for _ in range(n):
        H.append(x)
        x <<= 1
        if x >> m:
            x ^= f
    assert x == 1 and len(set(H)) == n
    rng = Random(n)
    word = sum(1 << j for j in range(0,n,n//p))
    g = p

    def consider(js):
        nonlocal g, word
        v, w = 0, 0
        for j in js:
            v ^= H[j]
            w ^= 1 << j
        z = v ^ w  # the low m monomials encode the field element v
        k = z.bit_count()
        if k & 1 and k < g:
            word, g = z, k

    for j in range(m,n):
        consider((j,))
    extras = range(m,n)
    for k in (2,3,4):
        if g < lower or len(extras) < k:
            break
        it = (combinations(extras,k) if comb(len(extras),k) <= 3072 else
              (rng.sample(extras,k) for _ in range(3072)))
        for js in it:
            consider(js)
            if g < lower:
                break
    assert word.bit_count() == g and g%2 and rem(word,f) == 0
    if lower > g:
        return "explicit odd relation vs volume", (hex(f),g,lower)

    # Count distinct exact trace weights witnessed, not their frequencies.
    # Each weight gives two distinct eigenvalues of the lifted graph; no
    # two different weights yield the same pair. DR then requires d>=2s-1.
    bits = sum((x&1)<<j for j,x in enumerate(H))
    mask = (1<<n)-1
    weights = {0}
    for _ in range(3):
        directions = []
        for j in rng.sample(range(m), min(13,m)):
            directions.append(((bits << j)&mask) | (bits >> (n-j)))
        v = 0
        for i in range(1,1<<len(directions)):
            v ^= directions[(i & -i).bit_length()-1]
            weights.add(v.bit_count())
            if 2*len(weights)-1 > g:
                assert all(w%2 == 0 for w in weights)
                return "explicit odd relation vs spectrum", (hex(f),g,sorted(weights))
    # Cheap direct c_2 test on distances represented by 1+h.
    S = set(H)
    first = None
    for j in rng.sample(range(1,n), min(100,n-1)):
        z = 1 ^ H[j]
        b = sum((z ^ y) in S for y in H)
        if first is None:
            first = (j,b)
        elif b != first[1]:
            return "non-DR shell 2", (hex(f),first,(j,b))
    return "unresolved", (g,lower,2*len(weights)-1)

summary = Counter()
survivors = []
selected = {47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 103, 113, 127,
            137, 151, 167, 191, 199, 223, 239, 263}
for n in range(3,2048,2):
    m = int(n_order(2,n))
    if m <= 24:
        continue
    status, evidence = run(n,m,tuple(factorint(n)))
    summary[status] += 1
    if status == "unresolved":
        survivors.append((n,m,*evidence))
    if n in selected:
        print("n,m =",n,m,status,evidence,flush=True)
print("All odd n <= 2047 with ord_n(2)>24:",sum(summary.values()),dict(summary))
print("Unresolved (n,m,odd relation length,volume lower d,spectral lower d):",survivors)
```
