```python
from collections import Counter, defaultdict
from math import comb
from sympy import prevprime

Q = 1_000_000_007

def binomial_row(n):
    c = 1
    for k in range(n + 1):
        yield k, c
        if k < n:
            c = c * (n - k) // (k + 1)

def columns(p, a, n):
    A = [[0] * 4 for _ in range(p)]
    for k, c in binomial_row(n):
        b, j = divmod(k, p)
        w = -c if b.bit_count() & 1 else c
        col = A[j]
        for r in range(4):
            col[r] += w
            if r < 3:
                w *= k
    assert all(x % p == 0 for col in A for x in col)
    centered = [
        [sum(comb(r, d) * (-n)**(r-d) * 2**d * col[d]
             for d in range(r + 1)) for r in range(4)]
        for col in A
    ]
    assert all(centered[p-1-j][r] == (-1)**(a+r) * centered[j][r]
               for j in range(p) for r in range(4))
    return [tuple(x % Q for x in col) for col in A]

def half_sums(cols):
    # List index is the mask of signs set to +1; unset signs are -1.
    sums = [tuple(-sum(c[r] for c in cols) % Q for r in range(4))]
    for col in cols:
        delta = tuple(2*x % Q for x in col)
        sums += [tuple((x+d) % Q for x, d in zip(s, delta)) for s in sums]
    return sums

def verify(p, a, n, mask):
    v = tuple(1 if mask >> j & 1 else -1 for j in range(p))
    moments = [0] * 4
    F = bytearray(n + 1)
    for k, c in binomial_row(n):
        b, j = divmod(k, p)
        eps = -v[j] if b.bit_count() & 1 else v[j]
        F[k] = (1 + (-eps if k & 1 else eps)) // 2
        w = c * eps
        for r in range(4):
            moments[r] += w
            if r < 3:
                w *= k
    assert all(x % Q == 0 for x in moments)
    if any(moments):
        return False
    assert F[0] != F[2*p]
    windows = [0] * 4
    for j, c in binomial_row(n - 3):
        w = -c if j & 1 else c
        for t in range(4):
            windows[t] += w * F[t+j]
    assert windows == [0] * 4
    print("CERTIFICATE", (p, a, n), "v in j=0,...,p-1 order:", v,
          "exact epsilon moments:", moments, "exact F windows:", windows)
    return True

tested = skipped = assignments = modular_hits = integer_hits = 0
for p in (17, 19, 23, 29, 31):
    for a in (9, 11):
        n = p * 2**a - 1
        q = int(prevprime(n + 2))
        if n + 1 - q < 4:
            print("PRIME-EXCLUDED", (p, a, n), "prime:", q,
                  "deficit upper bound:", n + 1 - q)
            skipped += 1
            continue
        A = columns(p, a, n)
        h = p // 2
        left = half_sums(A[:h])
        right_neg = [tuple(-x % Q for x in s) for s in half_sums(A[h:])]
        assert len(left) * len(right_neg) == 2**p
        counts = []
        for length in (1, 2, 3):
            freq = Counter(s[:length] for s in left)
            counts.append(sum(freq[s[:length]] for s in right_neg))
        buckets = defaultdict(list)
        for mask, s in enumerate(left):
            buckets[s].append(mask)
        matches = [lo | (hi << h) for hi, s in enumerate(right_neg)
                   for lo in buckets.get(s, ())]
        counts.append(len(matches))
        assert counts[0] >= 2**((p+1)//2)  # all reflection-symmetric v
        hits = sum(verify(p, a, n, mask) for mask in matches)
        print("SEARCH", (p, a, n), "preceding prime:", q,
              "assignments:", 2**p, "survivors after moments 0,1,2,3:", counts,
              "integer four-zero hits:", hits)
        if (p, a) == (17, 9):
            print("n=8703 check, v all +1, raw epsilon moments mod Q:",
                  tuple(sum(col[r] for col in A) % Q for r in range(4)))
        tested += 1
        assignments += 2**p
        modular_hits += len(matches)
        integer_hits += hits

print("TOTAL", dict(searched=tested, prime_excluded=skipped,
                    assignments_searched=assignments, modular_four_zero=modular_hits,
                    integer_four_zero=integer_hits))
```
