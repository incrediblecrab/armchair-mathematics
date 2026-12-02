```python
from collections import Counter

M, N = 256, 4096
powers = [pow(3, r, M) for r in range(64)]
log3 = {t: r for r, t in enumerate(powers)}
assert len(log3) == 64 and not (set(log3) & {(-t) % M for t in log3})

# The first 63 bits split into 21 triples. Weight 42 forces exactly
# one zero per triple; avoiding 111 forces its position not to increase.
words = []
for a in range(22):
    for b in range(22 - a):
        zeros = [2]*a + [1]*b + [0]*(21-a-b)
        w = (1 << 63) - 1
        for i, p in enumerate(zeros):
            w ^= 1 << (3*i + p)
        assert w.bit_count() == 42 and not (w & (w >> 1) & (w >> 2))
        words.append(w)
assert len(set(words)) == 253

def positive_member(v, w):
    v %= N
    if not v:
        return False
    j = (v & -v).bit_length() - 1
    if j > 4:
        return False
    r = log3.get(((v >> j) * pow(3, -j, M)) % M)
    return r is not None and bool((w >> r) & 1)

# Look only for B_3(x,x,z) controlled entirely by the positive anchor.
# Such a witness eliminates every negative word and every negative unit.
witness_counts = []
first_r = Counter()
example = None
for w in words:
    count = 0
    for r in range(1, 64):
        if ((w >> (r-1)) & 3) != 3:
            continue
        x = 8 * pow(3, r+3, M)
        assert positive_member(x, w) and positive_member(2*x, w)
        for z in powers:
            cube = (x, x, z, 2*x, x+z, x+z, 2*x+z)
            if all(positive_member(v, w) for v in cube):
                if not count:
                    first_r[r] += 1
                    if example is None:
                        example = (f"{w:016x}", x, z, sorted({v % N for v in cube}))
                count += 1
    witness_counts.append(count)

print("M, N, words, eliminated, surviving:", M, N, len(words),
      sum(c > 0 for c in witness_counts), witness_counts.count(0))
print("witness (r,z) counts per word: min, max, total:",
      min(witness_counts), max(witness_counts), sum(witness_counts))
print("first witnessing r histogram:", sorted(first_r.items()))
print("example (word hex, x, z, distinct cube residues):", example)
```
