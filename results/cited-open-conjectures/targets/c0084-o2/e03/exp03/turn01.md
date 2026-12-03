```python
from collections import Counter

# Rows are coroot pairings; right_step computes M s_i in the simple-root basis.
A = ((2, -1, -1), (-1, 2, -1), (-2, -2, 2))
def right_step(M, i):
    return tuple(M[3*r+j] - A[i][j]*M[3*r+i]
                 for r in range(3) for j in range(3))

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

identity = (1,0,0, 0,1,0, 0,0,1)
mat = [identity]
index = {identity: 0}
word, length, support = [""], [0], [0]
parent, last, right = [-1], [-1], [[-1]*3]
for v, M in enumerate(mat):
    if length[v] == 13:
        break
    for s in range(3):
        N = right_step(M, s)
        w = index.get(N)
        if w is None:
            w = index[N] = len(mat)
            mat.append(N)
            word.append(word[v] + "abc"[s])
            length.append(length[v] + 1)
            support.append(support[v] | (1 << s))
            parent.append(v)
            last.append(s)
            right.append([-1]*3)
        right[v][s] = w
        right[w][s] = v

n = len(mat)
bit = [1 << i for i in range(n)]
down = [()] * n
up, cover_up = [0]*n, [0]*n
ideal, above = bit.copy(), bit.copy()
for w in range(1, n):
    p, s = parent[w], last[w]
    # All one-letter deletions of the BFS word, including nonreduced products.
    down[w] = (p,) + tuple(right[y][s] for y in down[p])
    assert len(set(down[w])) == length[w]
    for y in down[w]:
        assert 0 <= y < w and length[y] < length[w]
        up[y] |= bit[w]
        if length[y] + 1 == length[w]:
            cover_up[y] |= bit[w]
            ideal[w] |= ideal[y]
for w in reversed(range(n)):
    for y in down[w]:
        if length[y] + 1 == length[w]:
            above[y] |= above[w]

def degree(w, x):
    return length[x] + (up[x] & ideal[w]).bit_count()

positive, one = [0]*n, [0]*n
for w in range(n):
    for x in members(ideal[w]):
        q = degree(w, x) - length[w]
        assert q >= 0
        if q:
            positive[w] |= bit[x]
            if q == 1:
                one[w] |= bit[x]

counts = Counter()
replacement_hist = Counter()
origin = Counter()
by_length = Counter()
example = None

for v in range(n):
    if length[v] > 12 or support[v] != 7:
        continue
    counts["full_support_v"] += 1
    old = list(members(ideal[v]))
    eligible = []
    for x in old:
        if positive[v] & bit[x]:
            continue
        det = up[x] & positive[v]
        if det:
            counts["old_zero_pairs_with_detector"] += 1
            if not (det & ~one[v]):
                eligible.append((x, det))
    counts["eligible_v_x_pairs"] += len(eligible)

    for s, w in enumerate(right[v]):
        if length[w] != length[v] + 1:
            continue
        counts["ascents"] += 1
        image = sum(bit[right[u][s]] for u in old)
        B = image & ~ideal[v]
        assert ideal[w] == ideal[v] | B
        counts["eligible_v_s_x_triples"] += len(eligible)
        for x, det in eligible:
            if (up[x] & B).bit_count() != 1:
                continue
            counts["A_x_equals_1"] += 1
            erased = sum(bit[y] for y in members(det) if not (up[y] & B))
            assert erased == det & ~positive[w]
            if erased:
                counts["at_least_one_old_detector_erased_at_zero_x"] += 1
            if erased != det:
                continue
            counts["all_old_detectors_erased_at_zero_x"] += 1
            by_length[length[v], "erased"] += 1
            assert degree(w, x) == length[w]

            pos_above = above[x] & positive[w]
            repl = up[x] & positive[w]
            covers = repl & cover_up[x]
            longer = repl & ~covers
            assert not (repl & det) and not (repl & ~pos_above)
            replacement_hist[covers.bit_count(), longer.bit_count()] += 1
            for name, edges in (("cover", covers), ("longer", longer)):
                origin["old_vertex", name] += (edges & ideal[v]).bit_count()
                origin["new_vertex", name] += (edges & B).bit_count()
            if pos_above:
                counts["positive_above_after_erasure"] += 1
                by_length[length[v], "positive_above"] += 1
            if pos_above & positive[v]:
                counts["previously_positive_vertex_still_positive_above"] += 1
            if pos_above and not repl:
                counts["counterexample_triples"] += 1
                z = next(members(pos_above))
                key = (length[w], length[x], word[w], word[x], word[v])
                if example is None or key < example[0]:
                    example = (key, v, s, w, x, z, det)

print("sphere sizes 0..13:", [length.count(i) for i in range(14)])
for label in (
    "full_support_v", "ascents", "old_zero_pairs_with_detector",
    "eligible_v_x_pairs", "eligible_v_s_x_triples", "A_x_equals_1",
    "at_least_one_old_detector_erased_at_zero_x",
    "all_old_detectors_erased_at_zero_x", "positive_above_after_erasure",
    "previously_positive_vertex_still_positive_above", "counterexample_triples"
):
    print(label, counts[label])
print("replacement histogram (covers,longer): triples", sorted(replacement_hist.items()))
print("replacement edge incidences by origin and length:", sorted(origin.items()))
print("erasure and survival by length(v):", sorted(by_length.items()))
if example is not None:
    _, v, s, w, x, z, det = example
    def name(u):
        return word[u] or "e"
    print("CANDIDATE v,s,w,x,z:", name(v), "abc"[s], name(w), name(x), name(z))
    print("length(w), d_w(x), d_w(z):", length[w], degree(w,x), degree(w,z))
    print("old detectors (word,d_v,d_w):",
          [(name(y), degree(v,y), degree(w,y)) for y in members(det)])
    print("ALL upward neighbors (word,d_w):",
          [(name(y), degree(w,y)) for y in members(up[x] & ideal[w])])
```
