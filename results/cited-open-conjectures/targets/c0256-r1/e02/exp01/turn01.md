```python
from itertools import combinations, product
from collections import Counter

M = (1 << 64) - 1

def rot(s, k, n=64):
    k %= n
    return ((s << k) & ((1 << n) - 1)) | (s >> (n - k))

def bits(s):
    while s:
        v = s & -s
        yield v.bit_length() - 1
        s ^= v

def anchored_omissions(n, h):
    # Mark an omission at 0; each gap is 3 minus a deficit in {0,1,2}.
    deficit = 3*h - n
    for twos in range(deficit//2 + 1):
        for a in combinations(range(h), twos):
            a = set(a)
            for b in combinations([i for i in range(h) if i not in a], deficit-2*twos):
                b = set(b)
                s = pos = 0
                for i in range(h):
                    s |= 1 << pos
                    pos += 3 - 2*(i in a) - (i in b)
                assert pos == n
                yield s

def cycle_masks(h):
    return {rot(s, k, 32) for s in anchored_omissions(32, h) for k in range(32)}

def spread(s):
    return sum(1 << (2*i) for i in bits(s))

def representatives(step, odd):
    h = 64 - odd
    if step == 1:
        seeds = anchored_omissions(64, h)
    else:
        def interleaved():
            for a in range(11, h-10):
                u = [spread(s) for s in cycle_masks(a)]
                v = [spread(s) << 1 for s in cycle_masks(h-a)]
                for left, right in product(u, v):
                    yield left | right
        seeds = interleaved()
    seen = set()
    for s in seeds:
        if s not in seen:
            orbit = {rot(s, k) for k in range(64)}
            seen.update(orbit)
            yield M ^ s, len(orbit)

def matching(edges, k):
    # Edges b--(b+k). Peel a maximum matching from the path components.
    # Unpeeled components are full cycles, all of even length.
    count = 0
    while edges:
        starts = edges & ~rot(edges, k)
        if not starts:
            return count + edges.bit_count()//2
        count += starts.bit_count()
        edges &= ~(starts | rot(starts, k))
    return count

def screen(J, step, target):
    F = (1 << step) | (1 << (2*step))
    U = M ^ 1
    D = [0]*64
    for k in range(1, 33):
        H = J & rot(J, -k)
        if H.bit_count() > 32:
            U &= ~((1 << k) | (1 << (64-k)))
        else:
            d = 0
            for j in bits(H):
                d |= rot(H, -j)
                if d == M:
                    break
            D[k] = D[64-k] = d

    while U.bit_count() >= target and U & F == F:
        drop = 0
        for k in bits(U):
            # If k is selected, at least one endpoint of each matched edge
            # must be omitted, even if some endpoints are themselves forced.
            edges = D[k] & U & rot(U, -k)
            if U.bit_count() - matching(edges, k) < target:
                drop |= 1 << k
        if not drop:
            return U.bit_count()
        U &= ~drop
    return 0

for step, odd, expected in [(1,41,206976),(1,42,736),(2,41,208384),(2,42,1024)]:
    shapes = phases = 0
    remaining_shapes, remaining_phases = Counter(), Counter()
    for J, multiplicity in representatives(step, odd):
        assert J.bit_count() == odd and not (J & rot(J,step) & rot(J,2*step))
        shapes += 1
        phases += multiplicity
        n = screen(J, step, 81-odd)
        if n:
            remaining_shapes[n] += 1
            remaining_phases[n] += multiplicity
    print("x,odds =", 2*step, odd, "translation classes =", shapes,
          "all phased masks =", phases, "expected =", expected,
          "surviving classes by available evens =", dict(sorted(remaining_shapes.items())),
          "surviving phased masks =", sum(remaining_phases.values()), flush=True)
    assert phases == expected
```
