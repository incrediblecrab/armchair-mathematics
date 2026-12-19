```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

# Letters 0,1,2 are a1,a2,a3; 3,4,5 are b1,b2,b3.
# Push each b_i right until it reaches the next a_i or the end.
# Token 2*i+h denotes b_i^h a_i; the final mask records trailing b's.
E = ((), 0)

@cache
def mul(u, s):
    p, m = u
    if s >= 3:
        return p, m ^ (1 << (s - 3))
    bit = 1 << s
    if not (m & bit) and p and p[-1] // 2 == s:
        return p[:-1], m | ((p[-1] & 1) << s)
    return p + (2*s + int(bool(m & bit)),), m & ~bit

@cache
def word(u):
    p, m = u
    a = []
    for t in p:
        i = t // 2
        if t & 1:
            a.append(3+i)
        a.append(i)
    return tuple(a + [3+i for i in range(3) if m & (1 << i)])

def norm(a):
    u = E
    for s in a:
        u = mul(u, s)
    return u

@cache
def down(u):
    a = word(u)
    out = tuple(norm(a[:i] + a[i+1:]) for i in range(len(a)))
    assert len(set(out)) == len(a)
    assert all(len(word(v)) < len(a) for v in out)
    return out

def embedding(u, a):
    """1-based positions for a reduced subword of a representing u."""
    chosen = []
    for j in reversed(range(len(a))):
        v = mul(u, a[j])
        if len(word(v)) < len(word(u)):
            chosen.append(j+1)
            u = v
    assert u == E
    return chosen[::-1]

def show(a):
    return ''.join("abcABC"[s] for s in a) or "e"

def inspect(seq, eps):
    raw = tuple(s for i,h in zip(seq, eps)
                for s in ((3+i, i) if h else (i,))) + (3,4,5)
    w = norm(raw)
    L = len(raw)
    assert word(w) == raw and w[1] == 7
    ideal = {E}
    for s in raw:
        ideal |= {mul(u, s) for u in ideal}
    vs = sorted(ideal, key=lambda u: (len(word(u)), word(u)))
    ix = {u:i for i,u in enumerate(vs)}
    n = len(vs)
    rank = [len(word(u)) for u in vs]
    up = [[] for _ in vs]
    for j,u in enumerate(vs):
        for v in down(u):
            up[ix[v]].append(j)
    q = [rank[i] + len(up[i]) - L for i in range(n)]
    assert min(q) == 0 and q[ix[w]] == 0
    assert all(q[i] == q[ix[(p,7)]] for i,(p,m) in enumerate(vs))
    maxima = [i for i,(_,m) in enumerate(vs) if m == 7]
    assert len(maxima)*8 == n

    # Find witnesses using all vertices and just covers, independently
    # of whether any positive upward reflection neighbor survives.
    witness = [-1]*n
    for i in reversed(range(n)):
        if q[i]:
            witness[i] = i
        else:
            witness[i] = next((witness[j] for j in up[i]
                               if rank[j] == rank[i]+1 and witness[j] >= 0), -1)

    row = rows[L]
    row["tops"] += 1
    row["maximal_pairs"] += len(maxima)
    row["ideal_vertices"] += n
    need_this_top = False
    for i in maxima:
        if q[i]:
            continue
        row["zero"] += 1
        if witness[i] < 0:
            continue
        need_this_top = True
        row["need"] += 1
        pos = [j for j in up[i] if q[j] > 0]
        masks = Counter(7 ^ vs[j][1] for j in pos)
        mask_incidences.update(masks)
        pattern_counts[tuple(sorted(masks))] += 1
        survivors = masks[0]
        singles = sum(k in masks for k in (1,2,4))
        singleton_hist[singles] += 1
        survivors_hist[survivors] += 1
        if any(masks[k] for k in range(1,8)):
            row["some_blocked"] += 1
        if singles >= 2:
            row["distinct_singleton_failures"] += 1
        if not survivors:
            row["hits"] += 1
        covers_hist[sum(vs[j][1] == 7 and rank[j] == rank[i]+1 for j in pos)] += 1

        # Prefer actual hits; otherwise show the strongest independent
        # blocking with the fewest surviving positive maximal neighbors.
        key = (bool(survivors), -singles, survivors, L, rank[i], raw, word(vs[i]))
        if not best or key < best[0]:
            x = vs[i]
            z = (vs[witness[i]][0], 7)
            def detail(j):
                return (show(word(vs[j])), L+q[j], 7 ^ vs[j][1])
            best[:] = [key, {
                "indices": tuple(i+1 for i in seq), "exponents": eps,
                "w": show(raw), "length_w": L, "ideal_size": n,
                "x": show(word(x)), "degree_x": L+q[i],
                "z": show(word(z)), "degree_z": L+q[ix[z]],
                "x_positions_in_z": embedding(x, word(z)),
                "z_positions_in_w": embedding(z, raw),
                "all_maximal_up_(word,degree,missing_mask)":
                    [detail(j) for j in up[i] if vs[j][1] == 7],
                "all_positive_up_(word,degree,missing_mask)": [detail(j) for j in pos]
            }]
    row["tops_needing_detection"] += int(need_this_top)

rows = defaultdict(Counter)
mask_incidences, pattern_counts = Counter(), Counter()
singleton_hist, survivors_hist, covers_hist = Counter(), Counter(), Counter()
best = []
seqs = [s for s in product(range(3), repeat=6)
        if all(s.count(i) == 2 for i in range(3))
        and all(a != b for a,b in zip(s,s[1:]))
        and s.index(0) < s.index(1) < s.index(2)]
assert len(seqs) == 5
for seq in seqs:
    for eps in product((0,1), repeat=6):
        inspect(seq, eps)

print("Color-orbit index strings:", [''.join(str(i+1) for i in s) for s in seqs])
for L in sorted(rows):
    print("length", L, dict(rows[L]))
print("Totals:", dict(sum(rows.values(), Counter())))
print("Positive neighbor incidences by missing mask (bits 1,2,4 = b1,b2,b3):",
      sorted(mask_incidences.items()))
print("Intervals by set of observed missing masks:", sorted(pattern_counts.items()))
print("Intervals by number of distinct singleton failures:", sorted(singleton_hist.items()))
print("Intervals by number of positive maximal neighbors:", sorted(survivors_hist.items()))
print("Intervals by number of positive maximal covers:", sorted(covers_hist.items()))
if best:
    print("Example (abc = a1,a2,a3; ABC = b1,b2,b3):")
    for k,v in best[1].items():
        print(k, v)
```
