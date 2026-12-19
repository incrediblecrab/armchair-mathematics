```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

def prepare(s, n):
    labels = [sum(1 << x for x in A) for A in combinations(range(n), s)]
    q = len(labels)
    full = (1 << q) - 1
    eq = [[0] * q for _ in range(s + 1)]
    for i, x in enumerate(labels):
        for j, y in enumerate(labels):
            eq[(x & y).bit_count()][i] |= 1 << j
    rows = {0: [0]*q}
    for m in range(1, 1 << (s+1)):
        lo = m & -m
        rows[m] = [a | b for a,b in zip(rows[m-lo], eq[lo.bit_length()-1])]
    reps = [next(i for i, x in enumerate(labels)
                 if (x & labels[0]).bit_count() == l) for l in range(s)]
    return labels, full, rows, reps

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def triangle(data, ab, ac, bc):
    # All A,A,B,B,C,C paths, modulo fixing the first label and
    # taking one representative of each orbit of the second label.
    labels, F, rows, reps = data
    X, Y, Z = rows[ab], rows[ac], rows[bc]
    for y in reps:
        e = X[y] & ~X[0]
        f = F & ~(X[y] | X[0])
        g = F & ~(Y[y] | Y[0])
        if not (e and f and g):
            continue
        for z in bits(e):
            h = g & ~Z[z]
            if h.bit_count() < 2:
                continue
            for t in bits(f):
                u, v = h & Z[t], h & ~Z[t]
                if u and v:
                    return [0, y, z, t, next(bits(u)), next(bits(v))]
    return None

def complete_search_4(data, match):
    labels, _, rows, _ = data
    q = len(labels)
    F = (1 << (4*q))-1
    nb = []
    for c in range(4):
        for x in range(q):
            a = 0
            for d in range(4):
                b = ((1<<q)-1) ^ (1<<x) if c == d else rows[match[(c^d)-1]][x]
                a |= b << (d*q)
            nb.append(a)
    def extend(path, available):
        if len(path) == 6:
            return path
        x = path[-1]
        for y in bits(available & nb[x]):
            r = extend(path+[y], available & ~nb[x] & ~(1<<x))
            if r is not None:
                return r
    # Translations by XOR of clique numbers and permutations of [n]
    # are transitive on vertices in the matching templates.
    p = extend([0], F^1)
    if p is not None:
        assert len(set(p)) == 6
        assert all(bool(nb[p[i]] & (1<<p[j])) == (j == i+1)
                   for i,j in combinations(range(6),2))
        return [(i//q, labels[i%q]) for i in p]

def venn(path):
    labs = [x for c,x in path]
    return dict(sorted(Counter(sum(((x>>b)&1)<<i for i,x in enumerate(labs))
                               for b in range(max(labs).bit_length())).items()))

for n in range(4,13):
    data = prepare(2,n)
    for match in [(1,2,4), (6,5,3)]:
        path = complete_search_4(data,match)
        print("s=2 n=",n,"xor-masks",match,"P6",path,
              "Venn" if n==4 and path else "",
              venn(path) if n==4 and path else "", flush=True)

for s in (2,3,4):
    data = prepare(s,2*s)
    misses = []
    total = 0
    for triple in combinations(range(1,1<<(s+1)),3):
        if any((a&b) in (a,b) for a,b in combinations(triple,2)):
            continue
        total += 1
        if not any(triangle(data,*p) is not None for p in permutations(triple)):
            misses.append(triple)
    print("s",s,"n",2*s,"incomparable triangle mask triples",total,
          "without any AABBCC witness",len(misses),
          "first misses",misses[:50],flush=True)
```
