```python
from math import gcd
from collections import Counter

def classes(q):
    v = q*q+q+1
    units = [u for u in range(1, v) if gcd(u, v) == 1]
    reps = set()
    normalized = 0

    def visit(L, used):
        nonlocal normalized
        if len(L) == q+1:
            assert used.bit_count() == v-1
            normalized += 1
            for p in L:
                reps.add(min(tuple(sorted((u*(x-p)) % v for x in L if x != p))
                             for u in units))
            return
        for x in range(L[-1]+1, v-(q-len(L))):
            diffs = [(x-y) % v for y in L] + [(y-x) % v for y in L]
            mask = sum(1 << z for z in set(diffs))
            if mask.bit_count() == len(diffs) and not (used & mask):
                visit(L+(x,), used | mask)

    visit((0,1), (1 << 1) | (1 << (v-1)))
    return normalized, sorted(reps)

def independent(cols):
    piv = {}
    for a in cols:
        while a:
            b = a.bit_length()
            if b not in piv:
                piv[b] = a
                break
            a ^= piv[b]
        if not a:
            return False
    return True

def compact(n, B):
    # Column i = X^((u*i) mod n) mod f, with polynomial bits low degree first.
    d = len(B)
    top = 1 << d
    for u in range(1, n):
        if gcd(u, n) != 1:
            continue
        patterns = set()
        for t in range(n):
            pos = sorted((u*(b+t)) % n for b in B)
            patterns.add(tuple(x-pos[0] for x in pos))
        for f in range(top+1, 2*top, 2):
            powers = [1]
            for i in range(1, n):
                x = powers[-1] << 1
                powers.append(x ^ f if x & top else x)
            if all(independent(powers[x] for x in pat) for pat in patterns):
                cols = [powers[(u*i) % n] for i in range(n)]
                assert all(independent(cols[(b+t) % n] for b in B) for t in range(n))
                return u, hex(f), len(patterns)
    return None

def exact_pair_incidence(q, m, C):
    # Independent check: inclusion-exclusion on pairs of unions of subcubes.
    v = q*q+q+1
    n = v*m
    B = tuple(i for i in range(1, n) if i % v in (0, *C))
    D = [((1 << n)-1) ^ sum(1 << ((b+t) % n) for b in B) for t in range(n)]
    terms = []
    for r in range(v):
        rr = []
        for mask in range(1, 1 << m):
            cap = (1 << n)-1
            for j in range(m):
                if mask >> j & 1:
                    cap &= D[r+v*j]
            rr.append((cap, 1 if mask.bit_count() % 2 else -1))
        terms.append(rr)
    counts = [sum(e*h*(1 << (a&b).bit_count()) for a,e in terms[0] for b,h in terms[s])
              for s in range(1, v)]
    H = 1 << (m*q*q)
    coeff = 2*q*(m+1) + q*(q-1)*(m+1)**2
    assert (sum(counts) << (m*q)) == H*coeff
    return B, Counter(counts), sum(counts)

for q in range(2, 8):
    v = q*q+q+1
    total, reps = classes(q)
    print("order", q, "normalized lines", total, "punctured classes", len(reps), flush=True)
    for m in range(1, 4):
        H = 1 << (m*q*q)
        for C in reps:
            B, counts, I = exact_pair_incidence(q, m, C)
            if I > H or (q,m,C) == (3,3,(1,3,9)):
                print((q,m), C, "I", I, "H", H, "compact (u,f,#rank-patterns)",
                      compact(m*v,B), flush=True)
            else:
                print((q,m), C, "I/H =", f"{I}/{H}", "certified by incidence", flush=True)
```
