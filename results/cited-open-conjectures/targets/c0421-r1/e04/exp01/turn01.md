```python
from collections import Counter
from hashlib import sha256
from tempfile import NamedTemporaryFile

import numpy as np
from sympy import primerange

LIMIT = 131072
primes = list(map(int, primerange(3, LIMIT + 1)))

def in_logged_range(p):
    return (p <= 8192 or (p % 4 == 1 and p < 10000)
            or (p % 8 == 7 and p <= 16384)
            or (p % 8 == 5 and 16384 < p < 65536))

def next_nr(p, last):
    for c in range(last + 1, p):
        if pow(c, p // 2, p) == p - 1:
            return c
    return None

def direct(p, c):
    """Unscaled recurrence: return (first zero row or None, product mod p)."""
    a = b = product = 1
    for r in range(1, p // 2):
        a, b = b, (((2*r + 1) * (c if r & 1 else 1) * b - r*a)
                   * pow(r + 1, -1, p)) % p
        if b == 0:
            return r + 1, 0
        product = product * b % p
    return None, product

def products(candidates, invden):
    if len(candidates) < 24:
        return {p: direct(p, c)[1] for p, c in candidates.items()}

    # t_r = r! Q_r(c). All intermediate signed integers fit in int64:
    # each subtraction operand is less than LIMIT**3.
    ps = sorted(candidates, reverse=True)
    P = np.array(ps, dtype=np.int64)
    C = np.array([candidates[p] for p in ps], dtype=np.int64)
    a, b = np.zeros_like(P), np.ones_like(P)  # t_{-1} (unused), t_0
    num = np.ones_like(P)
    first = ps[0] not in invden
    assert all((p not in invden) == first for p in ps)
    if first:
        fact, den = np.ones_like(P), np.ones_like(P)
    end = ps[-1] // 2
    result = {}
    for r in range(ps[0] // 2):
        k = r + 1
        term = (2*r + 1) * b
        if r & 1:
            term *= C
        a, b = b, (term - (r*r)*a) % P
        num = (num*b) % P
        if first:
            fact = (fact*k) % P
            den = (den*fact) % P
        if k == end:
            p = int(P[-1])
            if first:
                invden[p] = pow(int(den[-1]), -1, p)
            result[p] = int(num[-1]) * invden[p] % p
            if len(P) == 1:
                break
            P, C, a, b, num = (v[:-1] for v in (P, C, a, b, num))
            if first:
                fact, den = fact[:-1], den[:-1]
            end = int(P[-1]) // 2
    assert len(result) == len(ps)
    return result

records = {}  # p -> (ordinal among positive nonresidues, c, exact product)
counterexamples = {}

def exhaust(p):
    hits = []
    for c in range(1, p):
        if pow(c, p // 2, p) != p - 1:
            continue
        row, B = direct(p, c)
        if B:
            return len(hits) + 1, c, B
        assert row is not None and 0 <= row <= p // 2
        hits.append((c, row))
    assert len(hits) == p // 2
    counterexamples[p] = hits
    print("CONJECTURE COUNTEREXAMPLE p, (c,zero row):", p, hits, flush=True)
    return None

def scan(label, group):
    remaining = {p: 0 for p in group}
    invden = {}
    for rank in range(1, 17):
        if not remaining:
            break
        candidates = {}
        for p, last in remaining.items():
            c = next_nr(p, last)
            if c is None:
                assert exhaust(p) is None
            else:
                candidates[p] = c
        remaining = {}
        for p, B in products(candidates, invden).items():
            c = candidates[p]
            if B:
                records[p] = rank, c, B
            else:
                remaining[p] = c
    for p in remaining:
        answer = exhaust(p)
        if answer:
            assert answer[0] > 16
            records[p] = answer
    hist = Counter(records[p][0] for p in group if p in records)
    print(label, "primes", len(group), "first-survivor ranks",
          sorted(hist.items()), "no survivor", len(group) - sum(hist.values()),
          flush=True)

priority = [p for p in primes if p > 8192 and p % 8 == 3]
gaps = [p for p in primes if p % 8 != 3 and not in_logged_range(p)]
controls = [p for p in primes if in_logged_range(p)]
assert sorted(priority + gaps + controls) == primes
scan("Priority: 3 mod 8 above 8192", priority)
scan("Other gaps in logged range scans", gaps)
scan("Previously covered ranges", controls)
assert set(records).isdisjoint(counterexamples)
assert set(records) | set(counterexamples) == set(primes)

for residue in (1, 3, 5, 7):
    group = [p for p in records if p % 8 == residue]
    print("mod 8 =", residue, "rank histogram",
          sorted(Counter(records[p][0] for p in group).items()))

maxrank = max(rank for rank, c, B in records.values())
hardest = sorted(p for p in records if records[p][0] == maxrank)
print("Maximum rank", maxrank, "at primes", hardest)
largest_c = max(c for rank, c, B in records.values())
print("Largest first-survivor c", largest_c, "at primes",
      sorted(p for p in records if records[p][1] == largest_c))

examples = {max(priority), max(records), hardest[0], hardest[-1]}
examples.update(min((p for p in group if p in records),
                    key=lambda p: (-records[p][0], p))
                for group in (priority, gaps, controls))
for p in sorted(examples & records.keys()):
    rank, c, B = records[p]
    probes = [x for x in range(1, c + 1) if pow(x, p // 2, p) == p - 1]
    assert len(probes) == rank and probes[-1] == c
    hits = [(x, direct(p, x)[0]) for x in probes[:-1]]
    assert all(row is not None for x, row in hits)
    assert direct(p, c) == (None, B) and B != 0
    print("Certificate (p,c,B)", (p,c,B), "rank", rank,
          "preceding (nonresidue,first zero row)", hits)

data = "".join(f"{p}\t{records[p][1]}\t{records[p][2]}\n"
               for p in sorted(records)).encode("ascii")
with NamedTemporaryFile(prefix="legendre-witnesses-", suffix=".tsv",
                        delete=False) as f:
    f.write(data)
    filename = f.name
print("Sorted TSV (p,c,B), no header:", filename, "rows", len(records),
      "SHA256", sha256(data).hexdigest())
print("Primes exhausting first 16 without a witness:",
      sorted(p for p in records if records[p][0] > 16) + sorted(counterexamples))
```
