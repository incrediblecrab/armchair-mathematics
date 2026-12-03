```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations

# Evaluate at B, then recover signed coefficients exactly. There are at most
# 15^21 chains (21 lower entries, each in 0..14). Each chain weight has
# degree <= 21 and coefficient L1 norm <= 2^21, so no digit is ambiguous.
B = 1 << 128
assert 2 * 30**21 < B
factor = tuple(1 - (-B)**m for m in range(7))

def unpack(v):
    out = []
    for _ in range(22):
        d = v % B
        if d > B // 2:
            d -= B
        out.append(d)
        v = (v - d) // B
    assert v == 0
    return tuple(out)

@cache
def multiplicities(row):
    return Counter(row)

@cache
def positive_parts(row):
    return tuple((h, m) for h, m in multiplicities(row).items() if h > 0)

def children(row, removed):
    # Write lower[i] = row[i+1] + increment[i]. The increments must
    # sum to row[0]-removed, and each is bounded by the corresponding gap.
    if not row[-1] <= removed <= row[0]:
        return
    last = len(row) - 2
    buf = [0] * (last + 1)

    def visit(i, left):
        base = row[i + 1]
        if i == last:
            if 0 <= left <= row[i] - base:
                buf[i] = base + left
                yield tuple(buf)
            return
        lo = max(0, left - (base - row[-1]))
        hi = min(left, row[i] - base)
        for inc in range(lo, hi + 1):
            buf[i] = base + inc
            yield from visit(i + 1, left - inc)

    yield from visit(0, row[0] - removed)

def six_pairings(lam):
    c = lam[3]

    @cache
    def branch(row, content):
        if len(row) == 1:
            return int(row == content), 0
        upper = multiplicities(row)
        full = tag = 0
        prefix = content[:-1]
        for mu in children(row, content[-1]):
            f, z = branch(mu, prefix)
            if not (f or z):
                continue
            w = 1
            for h, m in positive_parts(mu):
                if upper.get(h, 0) == m - 1:
                    w *= factor[m]
            full += w * f
            tag += w * z
        if len(row) == 4:
            tag = full if row == (c,) * 4 else 0
        return full, tag

    for p in permutations(range(3)):
        alpha = (c,) * 4 + tuple(lam[i] + lam[4 + p[i]] - c for i in range(3))
        assert min(alpha) >= 0 and sum(alpha) == sum(lam)
        f, z = branch(lam, alpha)
        yield alpha, unpack(f), unpack(z)
    branch.cache_clear()

cases = tagged_negative_cases = 0
degree_hist = Counter()
tag_negative_by_k = Counter()
untag_negative_by_k = Counter()
negative = []
closest = example = None

for gap in (3, 4):
    for pos in range(6):
        gaps = [2] * 6
        gaps[pos] = gap
        lam = tuple(sum(gaps[i:]) for i in range(7))
        for alpha, full, tag in six_pairings(lam):
            cases += 1
            untag = tuple(f - z for f, z in zip(full, tag))
            assert full[0] >= tag[0] > 0 and sum(tag) == 0
            # At t=-1 the defining symmetrizer reduces to the orbit sum.
            assert sum(full[::2]) == sum(full[1::2])
            degree_hist[max(k for k, f in enumerate(full) if f)] += 1
            tagged_negative_cases += int(min(tag) < 0)
            for k, (f, z, u) in enumerate(zip(full, tag, untag)):
                if f < 0:
                    negative.append((lam, alpha, k, f, z, u))
                if u < 0:
                    untag_negative_by_k[k] += 1
                if z < 0:
                    tag_negative_by_k[k] += 1
                    # Smallest surviving total relative to the tagged loss.
                    key = (Fraction(f, -z), lam, alpha, k)
                    if closest is None or key < closest:
                        closest = key
                        example = (lam, alpha, k, z, u, f, tag, full)

assert cases == 72
print("cases:", cases, "with a negative tagged coefficient:", tagged_negative_cases)
print("negative full coefficients (lambda, alpha, k, full, tagged, untagged):", negative)
print("full degree -> case count:", sorted(degree_hist.items()))
print("k -> negative tagged count:", sorted(tag_negative_by_k.items()))
print("k -> negative untagged count:", sorted(untag_negative_by_k.items()))
if example:
    lam, alpha, k, z, u, f, tag, full = example
    print("smallest full/abs(negative tag):", closest[0])
    print("lambda, alpha, k:", lam, alpha, k)
    print("tagged, untagged, full at k:", z, u, f)
    print("tagged coefficients k=0..21:", tag)
    print("full coefficients k=0..21:", full)
```
