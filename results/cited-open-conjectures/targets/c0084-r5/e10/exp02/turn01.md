```python
from collections import Counter

def simples(p):
    a, b = p
    return ((2-a, b), (b, a), (a, -b))

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

# BFS on the orbit gives a shortest word for each coset.
P = [(1, 0)]
idx = {P[0]: 0}
rank = [0]
word = [""]
parent = [None]
for i, p in enumerate(P):
    if rank[i] == 48:
        continue
    for s, r in enumerate(simples(p)):
        if r not in idx:
            idx[r] = len(P)
            P.append(r)
            rank.append(rank[i] + 1)
            word.append(str(s) + word[i])
            parent.append((s, i))

n = len(P)
B = [1 << i for i in range(n)]
lower = [1]
for j in range(1, n):
    s, i = parent[j]
    # Subwords of s*u either omit s or apply s to a subword of u.
    m = lower[i]
    for h in bits(lower[i]):
        m |= B[idx[simples(P[h])[s]]]
    assert m & B[j]
    lower.append(m)

above = [0]*n
for j, m in enumerate(lower):
    for i in bits(m ^ B[j]):
        assert rank[i] < rank[j]
        above[i] |= B[j]

def mirror(p, r):
    a, b = p
    c, d = r
    if b == d and (a+c) % 2 == 0:
        return ("X", (a+c)//2)
    if a == c and (b+d) % 2 == 0:
        return ("Y", (b+d)//2)
    if a+b == c+d and (c-b) % 2 == 0:
        return ("X-Y", c-b)
    if a-b == c-d and (c+b) % 2 == 0:
        return ("X+Y", c+b)
    return None

def quadrant(p):
    return tuple(1 if v >= 1 else -1 for v in p)

def transport(kind, sig):
    a, b = sig
    return {"X": (-a,b), "Y": (a,-b),
            "X-Y": (b,a), "X+Y": (-b,-a)}[kind]

adj = [0]*n
eligible = [0]*n
diag = [0]*n
cover = [0]*n
for i, p in enumerate(P):
    for j in range(i+1, n):
        h = mirror(p, P[j])
        if h is None:
            continue
        assert above[i] & B[j]
        adj[i] |= B[j]
        adj[j] |= B[i]
        if len(h[0]) > 1:
            diag[i] |= B[j]
        if transport(h[0], quadrant(p)) == quadrant(P[j]):
            eligible[i] |= B[j]
            if rank[j] == rank[i]+1:
                cover[i] |= B[j]

counts = Counter()
survivors = Counter()
covers = Counter()
signal = Counter()
examples = {}

for j, m in enumerate(lower):
    ids = list(bits(m))
    q = {i: (adj[i] & m).bit_count() - rank[j] for i in ids}
    assert min(q.values()) >= 0 and q[j] == 0
    pos = sum(B[i] for i in ids if q[i] > 0)
    counts["tops"] += 1
    counts["tops_with_positive"] += bool(pos)
    counts["comparable_pairs"] += len(ids)
    counts["zero_bases"] += len(ids) - pos.bit_count()
    decisive_top = False
    for i in ids:
        if q[i] or not (above[i] & pos):
            continue
        decisive_top = True
        counts["decisive_pairs"] += 1
        positive_images = above[i] & adj[i] & pos
        ok = eligible[i] & pos
        d = positive_images & diag[i]
        axial_ok = ok & ~diag[i]
        survivors[ok.bit_count()] += 1
        covers[(cover[i] & pos).bit_count()] += 1
        if d and not axial_ok:
            signal[(d.bit_count(), (d & ok).bit_count())] += 1
        if d & ~ok:
            counts["pairs_with_rejected_positive_diagonal"] += 1
        if not ok:
            counts["counterexamples"] += 1

        tags = ["decisive"]
        if d and not axial_ok:
            tags.append("diagonal_only_survivors_or_none")
        if d & ~ok and not axial_ok:
            tags.append("rejected_diagonal_without_axial_escape")
        if not ok:
            tags.append("counterexample")
        for tag in tags:
            if tag not in examples:
                k = next(bits((d & ~ok) or positive_images or (above[i] & pos)))
                examples[tag] = (j, i, k)
    counts["decisive_tops"] += decisive_top

print("counts", dict(counts))
print("positive eligible products per decisive pair", sorted(survivors.items()))
print("positive eligible covers per decisive pair", sorted(covers.items()))
print("signal (positive upward diagonal images, eligible among them): frequency",
      sorted(signal.items()))
for (j, i, k) in dict.fromkeys(examples.values()):
    print("example tags", [s for s, v in examples.items() if v == (j,i,k)])
    m = lower[j]
    def desc(h):
        return (P[h], word[h]+"02", 2+(adj[h]&m).bit_count())
    print("(vertex, maximal word, full degree) for top/base/witness",
          desc(j), desc(i), desc(k), "top length", rank[j]+2)
    for h in bits(adj[i] & above[i] & m):
        label = mirror(P[i], P[h])
        print(" upward image", label, desc(h),
              "transported/required quadrants",
              transport(label[0], quadrant(P[i])), quadrant(P[h]))
```
