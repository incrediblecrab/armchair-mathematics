```python
from collections import Counter

def rotations(x, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n - 1))

def rank(x):
    y = x
    shift = 1
    while x >> shift:
        y ^= y >> shift
        shift *= 2
    return y

def minrank(x, n):
    return min(rank(v) for v in rotations(x, n))

def gray(t):
    return t ^ (t >> 1)

def certificate(n, a):
    # Independent verifier: strings, left shifts by slicing, prefix XOR by hand.
    words = [format(gray(t), f"0{n}b") for t in range(a, a + 5)]
    def scan(w):
        p = r = 0
        for c in w:
            p ^= int(c)
            r = 2*r + p
        return r
    def shift(w, s):
        return w[s:] + w[:s]
    ranks = [[scan(shift(w,s)) for s in range(n)] for w in words]
    assert [row[0] for row in ranks] == list(range(a,a+5))
    assert min(ranks[0]) == a and min(ranks[4]) == a+4
    witnesses = []
    for i in (1,2,3):
        v = min(ranks[i])
        assert v < a+i
        witnesses.append((a+i, ranks[i].index(v), v))
    x, y = words[0], words[4]
    p = next(s for s in range(1,n+1) if shift(x,s) == x)
    distances = [sum(u != v for u,v in zip(x,shift(y,s))) for s in range(n)]
    assert p < n and x[:p].count("1") % 2 == 1
    assert min(distances) == distances[0] == 2
    print(dict(n=n, words=(x,y), ranks=(a,a+4),
               minimum_rotation_ranks=(min(ranks[0]),min(ranks[4])),
               interior_rank_left_shift_result=witnesses,
               period=p, root=x[:p], root_weight=x[:p].count("1"),
               relative_distance_counts=dict(sorted(Counter(distances).items()))),
          flush=True)

# Complete the excluded half of the same span-four search at the composites.
# Enumerate actual rotation orbits of odd-weight roots; no SAT constraints.
for n in (6,39,40):
    roots = {}
    hits = []
    for d in range(1,n):
        if n % d:
            continue
        seen = bytearray(1 << d)
        copies = ((1 << n)-1) // ((1 << d)-1)
        count = 0
        for u in range(1,(1 << d)-1):
            if seen[u] or not u.bit_count() % 2:
                continue
            orbit = set(rotations(u,d))
            for v in orbit:
                seen[v] = 1
            if len(orbit) != d:
                continue
            count += 1
            a = min(rank(v*copies) for v in orbit)
            b = a+4
            if b >= 1 << (n-1) or minrank(gray(b),n) != b:
                continue
            if all(minrank(gray(t),n) < t for t in range(a+1,b)):
                certificate(n,a)
                hits.append(a)
        roots[d] = count
    print("EXEMPT SCAN", dict(n=n, primitive_odd_nonconstant_orbits=roots,
                              predecessors=sum(roots.values()), hits=sorted(hits)),
          flush=True)
    if n == 6:
        assert hits == [14]
```
