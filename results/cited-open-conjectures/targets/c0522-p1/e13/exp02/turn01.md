```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb

def test(k, deletion):
    h = 2*k
    full = (1 << h) - 1
    nt = 5 if k == 9 else 4
    big = 3 + 3*nt
    group = [-1]*3 + [i for i in range(nt) for _ in range(3)]
    group += [nt]*(h-big)
    missing = set()
    if deletion != "none":
        missing.update((i, i) for i in range(5))
    if deletion == "C10":
        missing.update((i, (i+1) % 5) for i in range(5))
    if deletion == "C4+C6":
        missing.update(enumerate((1, 0, 3, 4, 2)))

    adj = [0]*(2*h)
    for u, v in combinations(range(2*h), 2):
        x, y = u % h, v % h
        if u//h == v//h:
            edge = x < 3 or y < 3 or group[x] == group[y]
        else:
            edge = (x < 3) == (y < 3) and (x-big, y-big) not in missing
        if edge:
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    @cache
    def canon(m):
        # Separators and triangles may be permuted independently on each side.
        # The five-clique vertices retain their labels.
        r = (m >> big) << big | ((1 << (m & 7).bit_count()) - 1)
        sizes = sorted(((m >> (3+3*i)) & 7).bit_count() for i in range(nt))
        for i, size in enumerate(sizes):
            r |= ((1 << size) - 1) << (3+3*i)
        return r

    def normalize(s):
        return canon(s & full) | (canon(s >> h) << h)

    @cache
    def p(s):
        if not s:
            return 1
        a, b = s & full, s & ~full
        pool = b if b and (not a or b.bit_count() < a.bit_count()) else a
        u = pool & -pool
        partners = adj[u.bit_length()-1] & s
        total = 0
        while partners:
            v = partners & -partners
            partners ^= v
            total += p(normalize(s ^ u ^ v))
        return total

    print(f"k={k} deletion={deletion} delta={min(m.bit_count() for m in adj)}")
    for d in range(3):
        ways = Counter(canon(sum(1 << v for v in vs))
                       for vs in combinations(range(h), d))
        census = Counter()
        for removed, ma in ways.items():
            for added, mb in ways.items():
                s = (full ^ removed) | (added << h)
                c = removed | ((full ^ added) << h)
                census[p(normalize(s)) > 0, p(normalize(c)) > 0] += ma*mb
        assert sum(census.values()) == comb(h, d)**2
        print(" exchanges", d, "counts (00,01,10,11):",
              [census[a,b] for a,b in ((0,0),(0,1),(1,0),(1,1))])

    # In local zero-based labels, exchange A0,A3 for B3,B4.
    removed, added = (1 << 0) | (1 << 3), (1 << 3) | (1 << 4)
    s = (full ^ removed) | (added << h)
    c = removed | ((full ^ added) << h)
    t = (1 << 3) | (7 << h)
    assert t & c == t
    rest = c ^ t
    sizes = []
    while rest:
        front = rest & -rest
        size = 0
        while front:
            u = front & -front
            front ^= u
            rest ^= u
            size += 1
            front |= adj[u.bit_length()-1] & rest
        sizes.append(size)
    print(" witness p(S), p(V-S), component sizes after barrier:",
          p(normalize(s)), p(normalize(c)), sorted(sizes))

test(9, "none")
for deletion in ("none", "matching", "C10", "C4+C6"):
    test(10, deletion)
```
