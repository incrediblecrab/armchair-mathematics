```python
from collections import Counter
from itertools import combinations

W = 255
masks = range(256)
size = int.bit_count

def subs(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask

def odd_families(mask, d, floor=0):
    if not d:
        yield ()
        return
    for s in subs(mask):
        if s > floor and size(s) % 2 and size(mask ^ s) >= d - 1:
            for tail in odd_families(mask ^ s, d - 1, s):
                yield (s,) + tail

def local(split, h):
    # Bits 0 and split are the endpoints of the exceptional missing H-edge.
    a, b = 1, 1 << split
    left = (1 << split) - 1
    right = W ^ left
    groups = (a, left ^ a, b, right ^ b)
    root = [right if (1 << i) & left else left for i in range(8)]
    root[0] ^= b
    root[split] ^= a
    assert 90 - 2 * (17 + sum(map(size, root)) // 2) == {1:44, 3:28}[split]
    seen_contact, result = set(), {}
    for contact in masks:
        if size(contact) != h:
            continue
        key = tuple(size(g & contact) for g in groups)
        if key in seen_contact:
            continue
        seen_contact.add(key)
        for d in range(min(5, h) + 1):
            # Outside the barrier, P contains p, T contains t; the d
            # other odd parts are nonempty disjoint subsets of contact.
            for cs in odd_families(contact, d):
                c = sum(cs)
                for tw in subs(W ^ c):
                    if size(tw) % 2:
                        continue
                    F = c | tw
                    for pw in subs(contact & ~F):
                        # s other outsiders in P; every one sees F and t in H.
                        s = 10 - d - size(F) - size(pw)
                        if s < 0 or (s + size(pw)) % 2 or h + s > 9:
                            continue
                        if s and size(F) + 1 > 9:
                            continue
                        parts = (pw, tw) + cs
                        rows = root.copy()
                        used = F | pw
                        for part in parts:
                            for i in range(8):
                                if part >> i & 1:
                                    rows[i] |= used ^ part
                        if rows[0] & b:
                            continue
                        # Both twins consume one degree at every row of W.
                        cap = [7 - size(rows[i]) - ((contact >> i) & 1)
                               - s * ((F >> i) & 1) for i in range(8)]
                        if min(cap) < 0:
                            continue
                        nfree = 13 - s
                        if sum(cap) < 2*nfree + s*max(0, 2-size(F)):
                            continue
                        if sum(min(x, nfree) for x in cap) < 2*nfree:
                            continue
                        # Canonical row-role counts, including target contact.
                        def sig(z):
                            return tuple((size(z & g & contact),
                                          size(z & g & ~contact)) for g in groups)
                        canon = (key, sig(pw), sig(tw), tuple(sorted(map(sig, cs))))
                        result[canon] = (d, cs, pw, tw, s, contact, tuple(cap))
    return list(result.values())

for split, hs in ((3, (2,)), (1, (2, 3))):
    for h in hs:
        found = local(split, h)
        print(f"root {split}+{8-split}, target contact size {h}: "
              f"{len(found)} local template orbits")
        hist = Counter()
        for d, cs, pw, tw, s, contact, cap in found:
            F = sum(cs) | tw
            hist[(d, tuple(sorted(map(size, cs))), size(F), size(pw), s,
                  bool(contact & 1), bool(pw & 1))] += 1
        print("  (barrier, other odd part sizes, common rows required of companions,"
              " P rows, outsider companions, target sees row 0, row 0 in P): count")
        for key, n in sorted(hist.items()):
            print(" ", key, n)
```
