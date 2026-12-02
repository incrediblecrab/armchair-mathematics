```python
import numpy as np
from itertools import accumulate, groupby

K = 10
PRIMES = (59, 73, 97)

def matrices(q):
    forbidden = set()
    for length in range(1, K + 1):
        prefix = q >> (K - length)
        if prefix & 1:
            r = prefix - 1  # first differing rank bit is 0 instead of 1
            forbidden.add(format(r ^ (r >> 1), f"0{length}b"))

    states = sorted({""} | {w[:i] for w in forbidden for i in range(len(w))},
                    key=len, reverse=True)
    index = {s: i for i, s in enumerate(states)}
    unsigned = np.zeros((len(states), len(states)), dtype=object)
    signed = unsigned.copy()
    for i, s in enumerate(states):
        for bit in "01":
            u = s + bit
            if any(u.endswith(w) for w in forbidden):
                continue
            j = index[next(t for t in states if u.endswith(t))]
            unsigned[i, j] += 1
            signed[i, j] += 1 if bit == "0" else -1
    return unsigned, signed

def below(p, q, unsigned, signed):
    u, s = (int(np.linalg.matrix_power(a, p).trace()) for a in (unsigned, signed))
    # q > 0 excludes 0^p from the tail. The rank prefix of 1^p is 1010101010.
    ones = int(q <= 0b1010101010)
    tail, ur = divmod(u + (p - 1) * ones, p)
    signed_tail, sr = divmod(s - (p - 1) * ones, p)
    assert ur == sr == 0
    full = ((1 << p) + 2 * (p - 1)) // p
    return full - tail, -signed_tail

# Independent control: scan the actual BRGC at p=11, keeping first occurrences.
def direct_control():
    p = 11
    mask = (1 << p) - 1
    seen = set()
    counts, signs = [0] * (1 << K), [0] * (1 << K)
    for r in range(1 << p):
        x = r ^ (r >> 1)
        key = min(((x << j) & mask) | (x >> (p - j)) for j in range(p))
        if key not in seen:
            seen.add(key)
            bucket = r >> (p - K)
            counts[bucket] += 1
            signs[bucket] += (-1) ** (x.bit_count() & 1)
    return list(zip(accumulate(counts), accumulate(signs)))

control = direct_control()
results = {p: [] for p in PRIMES}
for q in range(1, 1 << K):
    u, s = matrices(q)
    got = below(11, q, u, s)
    assert got == control[q - 1], (q, got, control[q - 1])
    for p in PRIMES:
        results[p].append(below(p, q, u, s))

print("Direct p=11 control: all 1023 unsigned and signed counts agree.")
for p, rows in results.items():
    bad = [(q, n, s) for q, (n, s) in enumerate(rows, 1) if s != n % 2]
    runs = []
    for s, group in groupby(enumerate(rows, 1), key=lambda item: item[1][1]):
        qs = [q for q, _ in group]
        runs.append((qs[0], qs[-1], s))
    print("p =", p, "violations =", len(bad), "first violations (q,N,S) =", bad[:3])
    print("Signed-count runs (first q, last q, S):", runs)
    print("Selected exact (q,N,S):", [(q, *rows[q - 1]) for q in (1, 256, 511, 682, 683)])
```
