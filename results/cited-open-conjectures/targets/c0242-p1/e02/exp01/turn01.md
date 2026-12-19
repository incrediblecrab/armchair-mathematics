```python
from collections import defaultdict
from math import comb, isqrt

n, lo, hi = 8437, 4155, 4282
N = n - 3
zero = (0, 0, 0, 0)

def signed_row(d):
    w = 1
    for k in range(d + 1):
        yield w
        w = -w * (d - k) // (k + 1)

# Compute the actual integer moment columns and the entire right-tail contribution.
band = []
tail = [0] * 4
for k, w in enumerate(signed_row(n)):
    if k < lo:
        continue
    col = tuple(w * k**r for r in range(4))
    if k <= hi:
        band.append(col)
    else:
        for r in range(4):
            tail[r] += col[r]

def subset_sums(cols, q):
    sums = [zero]
    for col in cols:
        sums += [tuple((a + b) % q for a, b in zip(s, col)) for s in sums]
    return sums  # Index is the block's bitmask; equal sums keep distinct indices.

primes = [q for q in range(hi + 1, n // 2, -1)
          if all(q % d for d in range(2, isqrt(q) + 1))]
states = [[0], [0]]  # Actual band bits, separately for right tails 0 and 1.
prev = hi + 1
print("prime  exposed_bits  right_tail_0  right_tail_1")
for q in primes:
    m = n - q
    cols = [tuple(x % q for x in col) for col in band]
    assert all(cols[k - lo] == zero for k in range(m + 1, q))
    left_start = n - prev + 1 - lo
    right_start = q - lo
    gap = prev - q
    left = subset_sums(cols[left_start:left_start + gap], q)
    right = defaultdict(list)
    for mask, s in enumerate(subset_sums(cols[right_start:right_start + gap], q)):
        right[s].append(mask << right_start)

    for b in (0, 1):
        next_states = []
        for old in states[b]:
            fixed = [b * (x % q) for x in tail]
            bits = old
            while bits:
                bit = bits & -bits
                col = cols[bit.bit_length() - 1]
                for r in range(4):
                    fixed[r] += col[r]
                bits ^= bit
            for mask, s in enumerate(left):
                target = tuple((-a - x) % q for a, x in zip(fixed, s))
                for rm in right.get(target, ()):
                    next_states.append(old | (mask << left_start) | rm)
        assert len(next_states) == len(set(next_states))
        states[b] = next_states
    if q == hi + 1:
        assert states == [[0], [0]]
    print(q, 2 * (hi + 1 - q), len(states[0]), len(states[1]), flush=True)
    prev = q

assert 2 * (hi + 1 - prev) == len(band) == 128
row = list(signed_row(N))
hits = 0
for b in (0, 1):
    for mask in states[b]:
        bits = [(mask >> i) & 1 for i in range(128)]
        F = [0] * lo + bits + [b] * (n - hi)
        assert len(F) == n + 1
        S = tuple(sum(w for j, w in enumerate(row) if F[h + j]) for h in range(4))
        M = tuple(b * tail[r] + sum(c[r] for c, bit in zip(band, bits) if bit)
                  for r in range(4))
        assert all(x % q == 0 for x in M for q in primes)
        assert (S == zero) == (M == zero)
        if not any(F):
            print("constant zero: S =", S)
            continue
        hits += int(S == zero)
        print("tails =", (0, b), "bits[4155..4282] =", ''.join(map(str, bits)))
        if F == [int(k >= 4219) for k in range(n + 1)]:
            assert S == tuple((-1)**(4219-h) * comb(N-1, 4218-h) for h in range(4))
            print("S = (-C(8433,4218), C(8433,4217), -C(8433,4216), C(8433,4215))")
        else:
            print("S =", S)
print("certified nonconstant counterexamples:", hits)
```
