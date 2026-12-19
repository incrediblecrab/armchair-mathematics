```python
from collections import defaultdict
from math import comb, gcd

n = 28
G = range(n)
U = [u for u in G if gcd(u, n) == 1]
rows = [sum(1 << x for x in range(r, n, 4)) for r in range(4)]
marked = [int(s, 16) for s in """
1111113 1111119 1111115 1111133 1111199 1111155 3333337
333333b 3333377 33333bb 5555557 5555577 777777f 77777ff
""".split()]

def image(b, u, t):
    return sum(1 << ((u*x + t) % n) for x in G if b >> x & 1)

def orbit(b, units):
    return {image(b, u, t) for u in units for t in G}

# Compare whole sets of labelled masks, independently of canonicalization.
positive = set().union(*(orbit(b, [u for u in U if u % 4 == 1]) for b in marked))
proved = set()
groups = defaultdict(list)
for p in (1, 2):
    for h in range(1, 8):
        b = sum(1 << x for x in G if
                (x % 4 == 0 and x % 7 < p) or
                ((1 << (x % 4)) & (h << 1)))
        proved.update(orbit(b, U))
for b in marked:
    groups[min(orbit(b, U))].append(b)
assert positive == proved and len(positive) == 784 and len(groups) == 10
print("Labelled symmetric difference:", len(positive ^ proved))

# Direct unrestricted certificate on each canonical mask, using all 28 shifts.
for b, preimages in sorted(groups.items()):
    copies = [image(b, 1, t) for t in G]
    f = sum((b & r) == r for r in rows)
    partial, = [b & r for r in rows if (b & r) not in (0, r)]
    P = sorted(x % 7 for x in G if partial >> x & 1)
    p = len(P)
    assert p in (1, 2)
    step = 1 if p == 1 else P[1] - P[0]
    labels = [1]*7 if p == 1 else [1, 2, 1, 2, 1, 2, 3]
    anchors = {sum(r for r in rows if (c & r) == r) for c in copies}
    star = 1 << (n - b.bit_count())
    no_anchor = sum(comb(4, i) * 127**(4-i) for i in range(f+1, 5))
    assert no_anchor < star

    # A member with exactly f full rows pins their union R in every member.
    # Inside that subcube every nonzero toggle hits every translate of B:
    # two sets differing by that toggle cannot share any translate.
    for R in anchors:
        assert R.bit_count() == 7*f
        toggles = [
            sum(1 << x for x in G if not (R >> x & 1) and
                (a & labels[(x * pow(step, -1, 7)) % 7]).bit_count() % 2)
            for a in range(1 << p)
        ]
        assert len(set(toggles)) == 1 << p
        assert all(toggles[a] ^ toggles[d] == toggles[a ^ d]
                   for a in range(1 << p) for d in range(1 << p))
        assert all(toggle & c for toggle in toggles[1:] for c in copies)
        assert (1 << (n - R.bit_count())) // len(toggles) == star

    print(f"B={b:07x} marked={','.join(f'{v:07x}' for v in preimages)}"
          f" no-tight-member-bound={no_anchor} exact-max={star} gain=0")
```
