```python
from collections import Counter
from math import comb, gcd

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

# Bit k of subcube[a] says that local ten-coordinate hole k is contained in a.
subcube = [1]
for a in range(1, 1024):
    b = a & -a
    v = subcube[a ^ b]
    subcube.append(v | (v << b))

def census(n):
    full = (1 << n) - 1
    def rot(x, t):
        t %= n
        return ((x << t) & full) | (x >> (n - t))

    units = [u for u in range(n) if gcd(u, n) == 1]
    visited = bytearray(1 << n)
    classes, labelled, oversized, oversized_classes, matched = (Counter() for _ in range(5))
    peaks, samples, unresolved = {}, [], []
    D = 1023
    while D <= full:
        b = D & -D
        z = D + b
        nextD = z | (((D ^ z) >> 2) // b)
        if visited[D]:
            D = nextD
            continue
        coords = list(bits(D))
        orbit = set()
        for u in units:
            image = sum(1 << (u*i % n) for i in coords)
            orbit.update(rot(image, t) for t in range(n))
        for image in orbit:
            visited[image] = 1

        blocks = [rot(D, t) for t in range(n)]
        assert len(set(blocks)) == n
        r = max((D & block).bit_count() for block in blocks[1:])
        classes[r] += 1
        labelled[r] += len(orbit)

        single = [sum(1 << t for t, block in enumerate(blocks) if (block >> i) & 1)
                  for i in coords]
        trace = [subcube[sum(1 << j for j, i in enumerate(coords) if (block >> i) & 1)]
                 for block in blocks]
        W = [full] * 1024
        layers = [0] * (n + 1)
        for k in range(1024):
            if k:
                b = k & -k
                W[k] = W[k ^ b] & single[b.bit_length() - 1]
            layers[W[k].bit_count()] |= 1 << k
        for m in range(n - 1, 2, -1):
            layers[m] |= layers[m + 1]

        # A translate of every possible anchor lies in D. Quotient only the
        # choice of anchor by translation, never the choice of family.
        seenP = set()
        had_oversize = False
        for P in sorted(set(W)):
            m = P.bit_count()
            if m < 3 or P in seenP:
                continue
            ts = list(bits(P))
            seenP.update(rot(P, -t) for t in ts)
            total = 0
            pieces = []
            for j, t in enumerate(ts):
                local = layers[m]
                # Assign a hole to the first block in P that contains it.
                for s in ts[:j]:
                    local &= ~trace[(s - t) % n]
                total += local.bit_count()
                pieces.append((t, local))
            if r not in peaks or total > peaks[r][0]:
                peaks[r] = (total, coords, ts)
            if total <= 1024:
                continue

            oversized[r] += 1
            had_oversize = True
            weights = Counter(rot(W[k], t) for t, local in pieces for k in bits(local))
            assert sum(weights.values()) == total
            keys = sorted(weights, key=lambda w: (w.bit_count(), w))
            need = total - 1024
            pairs = 0
            for j, v in enumerate(keys):
                if pairs >= need:
                    break
                for u in keys[j+1:]:
                    if not weights[v] or pairs >= need:
                        break
                    if weights[u] and not (v & u):
                        take = min(weights[v], weights[u], need - pairs)
                        weights[v] -= take
                        weights[u] -= take
                        pairs += take
            record = (coords, ts, total, pairs)
            if pairs == need:
                matched[r] += 1
                if len(samples) < 8:
                    samples.append(record)
            else:
                unresolved.append(record)
        oversized_classes[r] += int(had_oversize)
        D = nextD

    assert sum(labelled.values()) == comb(n, 10)
    print("n =", n, "labelled =", sum(labelled.values()), "affine classes =", sum(classes.values()))
    print("r : classes, labelled, largest pool, maximizing D, anchor shifts,"
          " oversized classes, oversized anchor orbits, closed by matching")
    for r in sorted(classes):
        print(r, classes[r], labelled[r], *peaks[r], oversized_classes[r], oversized[r], matched[r])
    print("Matching examples (D, anchor shifts, pool size, disjoint conflicts):", samples)
    print("Unresolved count:", len(unresolved), "first 20:", unresolved[:20], flush=True)

for n in (21, 23):
    census(n)
```
