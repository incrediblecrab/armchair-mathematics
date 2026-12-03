```python
from itertools import product
from collections import Counter
import random
import numpy as np

class Space:
    def __init__(self):
        self.pivots = {}
        self.basis = []

    def encode(self, x):
        label = 0
        while x:
            k = x.bit_length()
            pivot = self.pivots.get(k)
            if pivot is None:
                bit = 1 << len(self.basis)
                self.pivots[k] = (x, bit)
                self.basis.append(x)
                return label ^ bit
            x ^= pivot[0]
            label ^= pivot[1]
        return label

    def decode(self, label):
        x = 0
        while label:
            b = label & -label
            x ^= self.basis[b.bit_length() - 1]
            label ^= b
        return x

def packed(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")

def verify(params):
    s = len(params)
    m = 1 << s
    D = m // 2
    q = tuple(1 << i for i, t in enumerate(params) for _ in range(t - (i == 0)))
    ranges = tuple(range(m // qi) for qi in q)
    a = np.array(list(product(*ranges)), dtype=np.int32)
    n = len(a)
    mask = (1 << n) - 1

    # Bit j of every ring-coordinate value, packed across all columns (6).
    def planes(values):
        return tuple(packed((values >> j) & 1) for j in range(s))

    terms = [[planes(a[:, i] * qi * v) for v in ranges[i]]
             for i, qi in enumerate(q)]

    def add(x, y):
        carry = 0
        out = []
        for j in range(s):
            t = x[j] ^ y[j]
            out.append(t ^ carry)
            if j + 1 < s:
                carry = (x[j] & y[j]) | (t & carry)
        return out

    # Gray expansion (3) is linear and injective on the concatenated digit
    # planes: h=0 gives the top digit and h=e_j recovers each lower digit.
    full, cutoff = Space(), Space()
    small_a = packed((a @ np.array(q)) <= D)
    small_mask = sum(small_a << (n*j) for j in range(s))
    labels, by_support = [], [[] for _ in range(len(q) + 1)]
    small_rows = 0

    def walk(i, digits, weight, support):
        nonlocal small_rows
        if i == len(q):
            row = sum(x << (n*j) for j, x in enumerate(digits))
            label = full.encode(row)
            labels.append(label)
            by_support[support].append(label)
            if weight <= D:
                small_rows += 1
                cutoff.encode(row & small_mask)
            return
        for v, term in enumerate(terms[i]):
            walk(i+1, add(digits, term) if v else digits,
                 weight + q[i]*v, support + (v != 0))

    for u in range(m):
        walk(0, tuple(mask if (u >> j) & 1 else 0 for j in range(s)), u, 0)
    C = set(labels)
    assert len(labels) == len(C) and 0 in C

    cumulative = Space()
    increments = []
    for group in by_support:
        before = len(cumulative.basis)
        for label in group:
            cumulative.encode(label)
        increments.append(len(cumulative.basis) - before)

    # K is contained in C. A failed translation supplies a word c that
    # simultaneously excludes every candidate x for which x XOR c is absent.
    probes = labels.copy()
    random.Random(37).shuffle(probes)
    candidates, K, generators = C.copy(), {0}, []
    cuts = []
    while candidates != K:
        x = min(candidates - K)
        witness = next((c for c in probes if (x ^ c) not in C), None)
        if witness is None:
            generators.append(x)
            K.update([k ^ x for k in K])
        else:
            candidates = {y for y in candidates if (y ^ witness) in C}
            cuts.append(len(candidates))
    assert K <= C and len(K) == 1 << len(generators)

    km = [v for v, label in zip(product(range(m), *ranges), labels) if label in K]
    intercepts = sorted({v[0] for v in km})
    slopes = [sorted({qi*v[i+1] for v in km}) for i, qi in enumerate(q)]

    def gray(row):
        d = [(row >> (n*j)) & mask for j in range(s)]
        out = 0
        for h in range(D):
            block = d[-1]
            for j in range(s-1):
                if (h >> j) & 1:
                    block ^= d[j]
            out |= block << (h*n)
        return out

    # Partition coordinates by evaluations of an actual kernel basis.
    blocks = [(1 << (D*n)) - 1]
    for g in generators:
        word = gray(full.decode(g))
        blocks = [b for old in blocks for b in (old & word, old & ~word) if b]
    gray_basis = [gray(row) for row in full.basis]
    profile = Counter()
    for block in blocks:
        projected = Space()
        for word in gray_basis:
            projected.encode(word & block)
        profile[(block.bit_count(), len(projected.basis))] += 1

    print("parameters, q, length, size:", params, q, D*n, len(C))
    print("full rank, support increments:", len(full.basis), increments)
    print("cutoff rows, columns, rank:", small_rows, s*small_a.bit_count(), len(cutoff.basis))
    print("kernel size, dimension, successive candidate counts:", len(K), len(generators), cuts)
    print("kernel intercepts and slope projections:", intercepts, slopes)
    print("(kernel block size, punctured rank) -> multiplicity:", dict(profile), flush=True)

for params in [(3, 4, 0), (2, 1, 2, 2)]:
    verify(params)
```
