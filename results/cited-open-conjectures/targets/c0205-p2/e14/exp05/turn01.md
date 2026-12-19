```python
from itertools import combinations, product, chain
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def subsets(xs, n):
    return combinations(xs, n) if 0 <= n <= len(xs) else ()

# Local class order is (P1,P2) on P and (Q2,Q1) on Q.
# Both internal blocks therefore have pre-switch row and column sums (3,4).
masks, blocks = [], []
for z in range(4):
    for a, b, c, d in product(subsets(range(1, 5), 3-z),
                              subsets(range(5), z),
                              subsets(range(5), z),
                              subsets(range(1, 5), 4-z)):
        if 1 not in d:
            continue
        offsets = (a, b, c, d)
        rows = [0]*10
        for i, j in product(range(2), repeat=2):
            for t, h in product(range(5), offsets[2*i+j]):
                rows[5*i+t] |= 1 << (5*j+(t+h)%5)
        assert [x.bit_count() for x in rows] == [3]*5+[4]*5
        assert [sum((x >> v) & 1 for x in rows) for v in range(10)] == [3]*5+[4]*5
        assert rows[5] & (1 << 6)
        rows[5] ^= 1 << 6
        masks.append(offsets)
        blocks.append(rows)

M = len(masks)
ALL = (1 << M)-1
F = (1 << 10)-1
print("masks per half:", M, "labeled completions per delta:", M*M, flush=True)

# avoid[u][R] is the bitset of internal masks having no u -> R arc.
avoid = []
for u in range(10):
    single = [ALL ^ sum(1 << i for i, rows in enumerate(blocks) if rows[u] >> v & 1)
              for v in range(10)]
    tab = [ALL]*(F+1)
    for r in range(1, F+1):
        bit = r & -r
        tab[r] = tab[r ^ bit] & single[bit.bit_length()-1]
    avoid.append(tab)

half = [[] for _ in range(4)]
for size in range(4):
    for ss in combinations(range(10), size):
        rem = F ^ sum(1 << v for v in ss)
        l = rem
        while True:
            r = rem ^ l
            compatible = ALL
            for u in bits(l):
                compatible &= avoid[u][r]
                if not compatible:
                    break
            if compatible:
                half[size].append((l, r, compatible))
            if not l:
                break
            l = (l-1) & rem
print("feasible labeled half-partitions by separator size:", list(map(len, half)), flush=True)

heavy = ([(t, 5+t) for t in range(5)] + [(t, t) for t in range(5)]
         + [(5+t, t) for t in range(5)] + [(5, 6)])
H = len(heavy)
assert H == 16
fromP = [sum(1 << j for j, (u,v) in enumerate(heavy) if l >> u & 1) for l in range(F+1)]
intoQ = [sum(1 << j for j, (u,v) in enumerate(heavy) if r >> v & 1) for r in range(F+1)]

def reverse_edges(delta):
    return [(t, (t+delta)%5) for t in range(5)] + [(5, 6)]

best = None
total_hist = Counter()
for delta in range(5):
    rev = reverse_edges(delta)
    revdest = [sum(1 << v for u,v in rev if l >> u & 1) for l in range(F+1)]
    # For each cut, the pairs of compatible masks form an exact Cartesian product.
    # Column 0 = empty crossing (connectivity failure); column j+1 = only heavy arc j.
    rectangles = {}
    for dp, ps in enumerate(half):
        qs = [(l, r, aq, revdest[l], intoQ[r]) for l,r,aq in chain.from_iterable(half[:4-dp])]
        for lp, rp, ap in ps:
            union = rectangles.setdefault(ap, [0]*(H+1))
            possible = fromP[lp]
            for lq, rq, aq, dest, ends in qs:
                if rp & dest or not (lp or lq) or not (rp or rq):
                    continue
                cross = possible & ends
                if not (cross & (cross-1)):
                    union[cross.bit_length()] |= aq

    covered = [[0]*(H+1) for _ in range(M)]
    for ap, union in rectangles.items():
        nonzero = [(j,b) for j,b in enumerate(union) if b]
        for i in bits(ap):
            row = covered[i]
            for j,b in nonzero:
                row[j] |= b

    hist = Counter()
    for i, row in enumerate(covered):
        good = ALL ^ row[0]
        if not good:
            continue
        # Bucket Q masks by the exact number of individually witnessed heavy arcs.
        bins = [good]
        for w in row[1:]:
            bins = [(x & ~w) | (y & w) for x,y in zip(bins+[0], [0]+bins)]
        assert sum(b.bit_count() for b in bins) == good.bit_count()
        for h,b in enumerate(bins):
            if b:
                hist[h] += b.bit_count()
                if best is None or h > best[0]:
                    best = (h, delta, i, (b & -b).bit_length()-1)
    total_hist.update(hist)
    print("delta", delta, "not strongly 4-connected", M*M-sum(hist.values()),
          "strong histogram {#critical heavy: #graphs}", dict(sorted(hist.items())), flush=True)

print("aggregate strong histogram:", dict(sorted(total_hist.items())))
if best is not None:
    h, delta, i, j = best
    print("best:", best, "P offsets:", masks[i], "Q offsets:", masks[j])
    # Independent check on the best completion in the original 20-vertex digraph.
    # Global labels: P1=0..4, P2=5..9, Q2=10..14, Q1=15..19.
    rows = blocks[i][:] + [r << 10 for r in blocks[j]]
    for u,v in heavy:
        rows[u] |= 1 << (10+v)
    for u,v in reverse_edges(delta):
        rows[10+u] |= 1 << v
    tr = [sum(1 << u for u in range(20) if rows[u] >> v & 1) for v in range(20)]
    edges = [(u,v) for u in range(20) for v in bits(rows[u])]
    degrees = Counter((tr[u].bit_count(), rows[u].bit_count()) for u in range(20))
    actual_heavy = {(u,v) for u,v in edges if rows[u].bit_count()>4 and tr[v].bit_count()>4}
    assert len(edges) == 90 and actual_heavy == {(u,10+v) for u,v in heavy}
    assert degrees == {(4,5):10, (5,4):10}
    assert not any(r >> u & 1 for u,r in enumerate(rows))

    FULL = (1 << 20)-1
    def reach(adj, start, live):
        seen = front = 1 << start
        while front:
            nxt = 0
            for u in bits(front):
                nxt |= adj[u]
            front = nxt & live & ~seen
            seen |= front
        return seen

    sets = [(s, FULL ^ sum(1 << u for u in s)) for z in range(4)
            for s in combinations(range(20), z)]
    passed = Counter()
    for s,live in sets:
        root = (live & -live).bit_length()-1
        assert reach(rows,root,live) == reach(tr,root,live) == live
        passed[len(s)] += 1
    witnesses, dispensable = {}, []
    for u,v in edges:
        rows[u] ^= 1 << v
        for s,live in sets:
            if not ((live >> u & 1) and (live >> v & 1)):
                continue
            l = reach(rows,u,live)
            if not (l >> v & 1):
                witnesses[u,v] = (s, tuple(bits(l)))
                break
        else:
            dispensable.append((u,v))
        rows[u] |= 1 << v
    assert len(witnesses) == 74+h and set(dispensable) <= actual_heavy
    print("arcs:", len(edges), "(in,out):", dict(degrees), "strong deletion checks:", dict(passed))
    print("critical arcs:", len(witnesses), "dispensable arcs:", dispensable)
    print("heavy cut certificates (edge: (S,L); R is the complement):",
          {e:witnesses[e] for e in sorted(actual_heavy) if e in witnesses})
```
