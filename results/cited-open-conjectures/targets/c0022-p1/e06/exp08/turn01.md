```python
from fractions import Fraction as Q
from math import comb

# F_2[X]/(X^11 + X^2 + 1), with X represented by 2.
def mul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & (1 << 11):
            a ^= (1 << 11) | 5
    return z

g = 1
for _ in range(89):
    g = mul(g, 2)
H = [1]
for _ in range(22):
    H.append(mul(H[-1], g))
assert len(set(H)) == 23 and mul(H[-1], g) == 1

# In either block, a relation is exactly an even subset with field sum zero:
# beta is nonzero and the trace of gamma times a zero sum is zero.
ways = [[0] * 2048 for _ in range(24)]
ways[0][0] = 1
for i, h in enumerate(H):
    for w in range(i + 1, 0, -1):
        for s, n in enumerate(ways[w - 1]):
            if n:
                ways[w][s ^ h] += n
pure = {w: ways[w][0] for w in range(0, 24, 2) if ways[w][0]}
print("Single-block relation counts by weight:", pure)
assert min(w for w in pure if w) == 8

volume = sum(comb(46, j) for j in range(4))
print("Radius-three volume:", volume, "syndrome capacity:", 2**13)
assert volume > 2**13

# A t-design has the same moments through degree t as a uniform delta-subset.
# J counts the selected first-block columns.
for delta in range(3, 7):
    allowed = tuple(range(2, delta, 2))
    t = delta // 2
    degree = 1 if t == 1 else 2
    def certificate(j):
        return j - 2 if degree == 1 else (j - 2) * (j - 4)
    assert all(certificate(j) == 0 for j in allowed)
    uniform = [Q(comb(23, j) * comb(23, delta - j), comb(46, delta))
               for j in range(delta + 1)]
    gap = sum(p * certificate(j) for j, p in enumerate(uniform))
    assert degree <= t and gap != 0
    print(f"delta={delta}, allowed J={allowed}, "
          f"certificate={'J-2' if degree == 1 else '(J-2)(J-4)'}, "
          f"support mean=0, design mean={gap}")

# Direct check of the backward-neighbor obstruction at beta=1, gamma=0.
A = [h | (1 << 11) for h in H]
B = [h | (1 << 12) for h in H]
steps = set(A + B)
for label, s in [("A[0]+A[1]", A[0] ^ A[1]), ("A[0]+B[0]", A[0] ^ B[0])]:
    assert s != 0 and s not in steps  # given representation has length two
    print(label, "distance=2, backward neighbors=", sum((s ^ v) in steps for v in steps))
```
