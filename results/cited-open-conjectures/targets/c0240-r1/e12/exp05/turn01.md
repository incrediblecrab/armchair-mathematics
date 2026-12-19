```python
from collections import Counter
from random import Random

n = 37
D = sorted({s * d % n for d in (2, 3, 4, 5, 13) for s in (-1, 1)})
hosts = [tuple((d + t) % n for d in D) for t in range(n)]
print("D:", D)
print("Nonzero shifts by overlap:", sorted(Counter(
    len(set(D).intersection(h)) for h in hosts[1:]
).items()))

def independent(columns, host):
    basis = [0] * 10
    for i in host:
        x = columns[i]
        while x:
            k = x.bit_length() - 1
            if basis[k] == 0:
                basis[k] = x
                break
            x ^= basis[k]
        else:
            return False
    return True

def find_certificate():
    # A power assignment can give a compact, reproducible certificate.
    for f in range(1025, 2048, 2):
        powers = [1]
        for _ in range(1, n):
            x = powers[-1] << 1
            powers.append(x ^ f if x & 1024 else x)
        for a in range(1, 19):
            columns = [powers[a * i % n] for i in range(n)]
            if all(independent(columns, h) for h in hosts):
                return columns, ("powers of x mod f over GF(2)", f, "multiplier", a)

    # Otherwise assign columns freely, keeping every partial host independent.
    rng = Random(37)
    through = [[t for t, h in enumerate(hosts) if i in h] for i in range(n)]
    for attempt in range(1, 2049):
        order = list(range(n))
        rng.shuffle(order)
        spans = [[0] for _ in hosts]
        columns = [0] * n
        for i in order:
            forbidden = set().union(*(spans[t] for t in through[i]))
            if len(forbidden) == 1024:
                break
            x = rng.choice([v for v in range(1, 1024) if v not in forbidden])
            columns[i] = x
            for t in through[i]:
                span = spans[t]
                span.extend([y ^ x for y in span])
        else:
            return columns, ("free columns", "attempt", attempt)
    return None, None

columns, method = find_certificate()
if columns is None:
    print("No ten-bit certificate found in this search; not an upper bound.")
else:
    # Independent exhaustive check: compute every subset XOR in every translate.
    counts = []
    for h in hosts:
        images = [0]
        for i in h:
            images.extend([y ^ columns[i] for y in images])
        counts.append(len(set(images)))
    assert counts == [1024] * 37
    print("Method:", method)
    print("Columns in residue order 0..36:", columns)
    print("Distinct subset XORs per host, histogram:", sorted(Counter(counts).items()))
    print("Exact unrestricted maximum: 1024; density: 2^-27")
```
