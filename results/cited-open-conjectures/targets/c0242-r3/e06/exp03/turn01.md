```python
from collections import defaultdict
from itertools import count, islice
from math import comb, gcd, isqrt

def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))

def signed_row(n):
    w = 1
    for k in range(n + 1):
        yield w
        w = -(w * (n - k) // (k + 1))

def subset_masses(weights):
    mask = mass = 0
    yield mask, mass
    for i in range(1, 1 << len(weights)):
        bit = i & -i
        mask ^= bit
        w = weights[bit.bit_length() - 1]
        mass += w if mask & bit else -w
        yield mask, mass

def join(weights, squares, target0, target2):
    left = defaultdict(list)
    for mask, mass in subset_masses(weights[:15]):
        left[mass].append(mask)
    mass_hits = 0
    joint = []
    for hi, mass in subset_masses(weights[15:]):
        for lo in left.get(target0 - mass, ()):
            mask = lo | (hi << 15)
            mass_hits += 1
            if sum(v for i, v in enumerate(squares) if mask >> i & 1) == target2:
                joint.append(mask)
    return mass_hits, joint

dims = list(islice((n for n in count(8266, 2)
                    if not any(prime(x) for x in range(n - 2, n + 2))), 8))
print("dimensions:", dims)
print("Columns: n P b | per start: (start, mass hits, joint hits, gcd excludes mass)"
      " | p, fixed-core M0 residues mod p (None if p does not divide all free masses)")
total = mass_total = joint_total = 0
for n in dims:
    m = n // 2
    p = next(x for x in range(m, 1, -1) if prime(x))
    half = list(islice(signed_row(n), m + 1))
    assert half[m] == (-1)**m * comb(n, m)
    folded = [w * (1 if k == m else 2) for k, w in enumerate(half)]
    for P in (7, 11):
        full_mass = sum(folded[k] for k in range(m, -1, -P))
        assert full_mass % P**((n - 1) // (P - 1)) == 0
        b = next(k for k, w in enumerate(half) if 2 * abs(w) >= abs(full_mass))
        data, residues = [], []
        for start in (b - 22, b - 15, b - 8):
            assert 0 < start and start + 30 <= m
            core = range(m, start + 29, -P)
            c0 = sum(folded[k] for k in core)
            c2 = sum(folded[k] * (n - 2*k)**2 for k in core)
            weights = folded[start:start + 30]
            squares = [w * (n - 2*(start + i))**2 for i, w in enumerate(weights)]
            hits, joint = join(weights, squares, -c0, -c2)
            obstruction = c0 % gcd(*weights) != 0
            assert not (obstruction and hits)
            residues.append(c0 % p if all(w % p == 0 for w in weights) else None)
            data.append((start, hits, len(joint), obstruction))
            total += 1
            mass_total += hits
            joint_total += len(joint)
            for mask in joint:
                def F(k):
                    k = min(k, n-k)
                    if k < start:
                        return 0
                    if k < start + 30:
                        return (mask >> (k-start)) & 1
                    return int((k-m) % P == 0)

                raw = [0]*4
                for k, w in enumerate(signed_row(n)):
                    if F(k):
                        for j in range(4):
                            raw[j] += w * k**j
                rows = [sum(abs(w) * (-1)**(j+t) * (2*F(j+t)-1)
                            for j, w in enumerate(signed_row(n-3))) for t in range(4)]
                assert F(0) == 0 and F(m) == 1 and raw == rows == [0]*4
                print("CERTIFICATE (n,P,start,mask), raw moments, resiliency rows:",
                      (n, P, start, hex(mask)), raw, rows)
        print(n, P, b, "|", data, "|", p, residues, flush=True)
print("transitions, mask assignments (with overlap), mass hits, joint hits:",
      total, total * 2**30, mass_total, joint_total)
```
