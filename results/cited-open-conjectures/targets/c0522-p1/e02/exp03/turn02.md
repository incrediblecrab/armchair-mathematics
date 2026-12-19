```python
from itertools import combinations
from collections import Counter

n = 18
full = (1 << n) - 1
word = 0x370fc680f
parent = list(range(9))
def root(x):
    while x != parent[x]:
        x = parent[x]
    return x

tree, chords = [], []
for t, (i, j) in enumerate(combinations(range(9), 2)):
    if word & (1 << t):
        a, b = root(i), root(j)
        if a != b:
            parent[a] = b
            tree.append((i, j))
        else:
            chords.append((i, j))
assert (len(tree), len(chords)) == (8, 10)
print("tree:", tree, "ordered chords:", chords)

def indices(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def lift(s):
    h = [1 << (x ^ 1) for x in range(n)]
    for t, (i, j) in enumerate(chords + tree):
        for b in (0, 1):
            x, y = 2*i+b, 2*j+(b ^ ((s >> t) & 1))
            h[x] |= 1 << y
            h[y] |= 1 << x
    assert all(m.bit_count() == 5 for m in h)
    return h

def pools(A, B, h):
    for a, b in combinations(indices(A), 2):
        if h[a] & (1 << b):
            continue
        C = B & h[a] & h[b]
        if C.bit_count() < 4:
            continue
        for c, d in combinations(indices(C), 2):
            if h[c] & (1 << d):
                continue
            R = C ^ (1 << c) ^ (1 << d)
            if any(R & ~((1 << e) | h[e]) for e in indices(R)):
                return True
    return False

def pool_pass(h):
    for i, j in combinations(range(9), 2):
        x = 2*i
        for y in (2*j, 2*j+1):
            A, B = h[x], h[y]
            if not (A & (1 << y) or A & B or pools(A, B, h) or pools(B, A, h)):
                return False
    return True

signs = [s for s in range(1024) if pool_pass(lift(s))]
assert len(signs) == 8
print("survivor chord masks:", signs, flush=True)

levels = {k: [] for k in (2, 4, 6, 8, 10)}
for m in range(1, full+1):
    if (k := m.bit_count()) in levels:
        levels[k].append(m)

def matching_counts(g):
    p = [0] * (full+1)
    p[0] = 1
    for level in levels.values():
        for m in level:
            z = m & -m
            r = m ^ z
            choices = r & g[z.bit_length()-1]
            count = 0
            while choices:
                w = choices & -choices
                count += p[r ^ w]
                choices ^= w
            p[m] = count
    return p

def connected(g):
    seen = 1
    while True:
        t = seen
        for x in indices(seen):
            t |= g[x]
        if seen == t:
            return seen == full
        seen = t

for s in signs:
    h = lift(s)
    g = [full ^ m ^ (1 << x) for x, m in enumerate(h)]
    assert connected(g) and all(m.bit_count() == 12 for m in g)
    edges = [(x, y) for x, y in combinations(range(n), 2) if g[x] & (1 << y)]
    assert len(edges) == 108
    p = matching_counts(g)
    bad8 = sum(p[m] == 0 for m in levels[8])
    fails_definition = sum(p[m] == 0 and p[full ^ m] > 0 for m in levels[8])
    print("s", s, "bad8", bad8, "unextendable-outside endpoint sets", fails_definition,
          "min p8", min(p[m] for m in levels[8]), "min p10", min(p[m] for m in levels[10]))
    assert any(p[m] for m in levels[10])
    if fails_definition:
        continue

    witness = {}
    frequency = Counter()
    for m in levels[8]:
        if not (p[m] and p[full ^ m]):
            continue
        # Every forced edge occurs in this one reconstructed perfect matching.
        r = m
        while r:
            z = r & -r
            x = z.bit_length()-1
            r ^= z
            for y in indices(g[x] & r):
                w = 1 << y
                if p[r ^ w]:
                    break
            else:
                raise AssertionError("positive count but no partner")
            if p[m] == p[m ^ z ^ w]:
                e = (x, y)
                frequency[e] += 1
                witness.setdefault(e, m)
            r ^= w
    free = [e for e in edges if e not in witness]
    print("  critical", len(witness), "dispensable", len(free),
          "histogram {valid witness sets per edge: edges}", dict(sorted(Counter(frequency[e] for e in edges).items())))
    if not free:
        print("  CANDIDATE base", hex(word), "chord mask", s,
              "edge -> (8-set mask, p8, p6, p10):",
              [(e, m, p[m], p[m ^ (1 << e[0]) ^ (1 << e[1])], p[full ^ m])
               for e, m in sorted(witness.items())])
        continue

    x, y = free[0]
    both = (1 << x) | (1 << y)
    gd = g.copy()
    gd[x] ^= 1 << y
    gd[y] ^= 1 << x
    assert connected(gd)
    q = matching_counts(gd)
    assert all(q[m] == p[m] - (p[m ^ both] if m & both == both else 0) for m in levels[8])
    assert any(q[m] for m in levels[10])
    assert all(not q[full ^ m] or q[m] for m in levels[8])
    mn = min(q[m] for m in levels[8] if m & both == both)
    print("  directly deleted", (x, y), "min residual count overall", min(q[m] for m in levels[8]),
          "min containing both", mn, "attained on",
          list(indices(next(m for m in levels[8] if m & both == both and q[m] == mn))), flush=True)
```
