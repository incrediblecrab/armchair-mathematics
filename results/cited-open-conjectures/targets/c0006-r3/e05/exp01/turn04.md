```python
from itertools import combinations, product
from collections import Counter
from time import monotonic

start = monotonic()

def forced_columns(cw, p):
    # cw[:p] is after the root in linear order; cw[p:] is before it.
    perm = list(range(p, len(cw))) + list(range(p))
    return [
        sum(1 << i for i, u in enumerate(perm[:j])
            if (cw[u] >= cw[v] if u < v else cw[v] >= cw[u]))
        for j, v in enumerate(perm)
    ]

def direct_ap(cols):
    return any((cols[e] >> a) & (cols[e] >> b) &
               (cols[d] >> b) & (cols[d] >> c) & 1
               for a,b,c,d,e in combinations(range(len(cols)), 5))

def fast_ap(cols):
    bad = 0
    for col in cols:
        if bad & (col & (col-1)):
            return True
        if col:
            bad |= col ^ (1 << (col.bit_length()-1))
    return False

# Two full classes: check the projected words and their cuts independently.
pair_ok = set()
pair_counts = Counter()
for ones in combinations(range(8), 4):
    cw = tuple(int(i in ones) for i in range(8))
    if any(2*sum(cw[:i]) > i for i in range(1,9)):
        continue
    for p in range(9):
        col = forced_columns(cw, p)
        assert direct_ap(col) == fast_ap(col)
        if not fast_ap(col):
            pair_ok.add((cw,p))
            pair_counts[p] += 1
print("accepted two-full-rank projections at cuts 0..8:",
      [pair_counts[i] for i in range(9)], flush=True)

# Enumerate tight-root words, first the linear prefix T, then H.  In
# clockwise order they are H,T.  The clockwise word is ballot for each
# pair of successive ranks since prefix upper + suffix lower is blue.
# An accepted transition adds *all* forced blue edges to the new vertex.
totals = Counter()
excess_hist = Counter()
edge_hist = Counter()
position_masks = [[0]*20 for _ in range(21)]
dfa_stats = {}
examples = {}
by_cut = {p: [] for p in range(21)}
for h in product(range(5), repeat=5):
    if all(x >= y for x,y in zip(h,h[1:])):
        by_cut[sum(h)].append(h)

for p in range(21):
    split = 20-p
    word = bytearray(20)
    cols = [0]*20
    # Build a trie for this cut, then identify equivalent suffix languages.
    trie = {}
    for h in by_cut[p]:
        def walk(i, counts, masks, crossed, bad, edge_count):
            if i == split and crossed is None:
                cm = tuple(sum(masks[:r+1]) for r in range(5))
                walk(i, (0,)*5, (0,)*5, cm, bad, edge_count)
                return
            if i == 20:
                totals[p] += 1
                cw = bytes(word[split:] + word[:split])
                if p not in examples:
                    examples[p] = cw
                    assert forced_columns(cw,p) == cols
                    assert not direct_ap(cols)
                node = trie
                for j, r in enumerate(cw):
                    position_masks[p][j] |= 1 << r
                    node = node.setdefault(r,{})
                ds = [x.bit_count() for x in cols]
                for col in cols:
                    while col:
                        bit = col & -col
                        ds[bit.bit_length()-1] += 1
                        col -= bit
                excess_hist[p,sum(max(0,d-5) for d in ds)] += 1
                edge_hist[p,edge_count-30] += 1
                return
            for r in range(5):
                if counts[r] >= (4 if crossed is None else h[r]):
                    continue
                if r and counts[r] == counts[r-1]:
                    continue
                col = sum(masks[r:]) | (crossed[r] if crossed is not None else 0)
                if bad & (col & (col-1)):
                    continue
                cc, mm = list(counts), list(masks)
                cc[r] += 1
                mm[r] |= 1 << i
                cols[i] = col
                word[i] = r
                newbad = bad | (col ^ (1 << (col.bit_length()-1)) if col else 0)
                walk(i+1, tuple(cc), tuple(mm), crossed, newbad,
                     edge_count+col.bit_count())
        walk(0, h, (0,)*5, None, 0, 0)
    intern = {}
    trans = [0]
    def merge(node):
        key = tuple((r,merge(child)) for r,child in sorted(node.items()))
        if key not in intern:
            intern[key] = len(intern)
            trans[0] += len(key)
        return intern[key]
    merge(trie)
    dfa_stats[p] = (len(intern), trans[0])
    del trie
    if monotonic()-start > 240:
        print("time limit after fully enumerating cut",p,flush=True)
        break

print("cut = number of red neighbours after root in linear order")
print("cut; exact accepted words; min/max forced cross-class blue edges;"
      " min/max compulsory degree excess; minimal partial DFA states/arcs")
for p in dfa_stats:
    es = [e for (a,e) in edge_hist if a == p]
    ds = [d for (a,d) in excess_hist if a == p]
    print(p, totals[p], (min(es),max(es)), (min(ds),max(ds)), dfa_stats[p])
print("accepted cut-word pairs by mandatory excess:",
      sorted(Counter({d:sum(v for (p,e),v in excess_hist.items() if e==d)
                      for p,d in excess_hist}).items()))
print("allowed ranks by clockwise red-neighbour position (1-based):")
for p in (0,5,10,15,20):
    if p in dfa_stats:
        print("cut",p,["".join(str(r+1) for r in range(5) if mask >> r & 1)
                       for mask in position_masks[p]])
print("seconds",round(monotonic()-start,2),flush=True)
```
