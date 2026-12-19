```python
from collections import Counter
from itertools import combinations

P = tuple(combinations(range(4), 2))
Q = [tuple(h for h in range(4) if h not in pair) for pair in P]
cross = {k for k, (i, j) in enumerate(P) if i < 2 <= j}

def steps(a):
    b, c, d, e = a
    return ((e-4, c, d, b+4), (c, b, d, e),
            (b, d, c, e), (b, c, e, d))

W = [(1, 2, 3, 4)]
idx = {W[0]: 0}
word = [()]
for u, a in enumerate(W):
    if len(word[u]) < 18:
        for s, b in enumerate(steps(a)):
            if b not in idx:
                idx[b] = len(W)
                W.append(b)
                word.append(word[u] + (s,))
R = [tuple(idx.get(b, -1) for b in steps(a)) for a in W]
L = list(map(len, word))
M = [b > c and d > e for b, c, d, e in W]

# Independent graph construction: fixing the two complementary entries
# fixes a right dihedral coset. Opposite parities swap the remaining
# residues, and the window sum forces the two shifts to be opposites.
gids, identifiers = [], {}
for a in W:
    gids.append([identifiers.setdefault((k, a[h], a[m]), len(identifiers))
                 for k, (h, m) in enumerate(Q)])

C, edge_classes, slice_classes = Counter(), Counter(), Counter()
samples = {}
for w, a in enumerate(W):
    n = L[w]
    if not (M[w] and a[1] < a[2] and a[3] < a[0]+4
            and len(set(word[w])) == 4):
        continue
    V = {0}
    for s in word[w]:
        V |= {R[u][s] for u in V}
    assert -1 not in V
    V = sorted(V)
    bins = {}
    for u in V:
        for g in gids[u]:
            bins.setdefault(g, ([], []))[L[u] % 2].append(u)
    deg = {u: sum(len(bins[g][1-L[u]%2]) for g in gids[u]) for u in V}
    assert min(deg.values()) >= n and deg[w] == n
    C["tops"] += 1
    for x in V:
        if not M[x]:
            continue
        C["pairs"] += 1
        if deg[x] != n:
            continue
        C["zero"] += 1
        p = L[x] % 2
        up, good, bad, tagged = [], [], [], []
        for k, g in enumerate(gids[x]):
            E, O = len(bins[g][p]), len(bins[g][1-p])
            for y in bins[g][1-p]:
                if L[y] <= L[x]:
                    continue
                up.append((k, y))
                if deg[y] > n:
                    (good if M[y] else bad).append((k, y))
                    if not M[y] and k in cross and E > O:
                        tagged.append((k, y, E, O))
        C["with_positive_up"] += bool(good or bad)
        C["with_eligible"] += bool(good)
        C["with_eligible_cover"] += any(L[y] == L[x]+1 for k, y in good)
        C["positive_forbidden_edges"] += len(bad)
        if not tagged:
            continue
        C["tagged_starts"] += 1
        colors = {k for k, y in good}
        directions = {k for k, y, E, O in tagged}
        def cls(k):
            return (k in colors, bool(colors - {k}))
        edge_classes.update(cls(k) for k, y, E, O in tagged)
        slice_classes.update(cls(k) for k in directions)
        C["all_tagged_directions_have_same_slice_detector"] += directions <= colors
        C["some_tag_has_different_slice_detector"] += any(colors - {k} for k in directions)
        C["all_tagged_directions_have_same_slice_cover"] += all(
            any(h == k and L[y] == L[x]+1 for h, y in good) for k in directions)
        if not directions <= colors:
            label = "missing_same_slice"
        elif not all(colors - {k} for k in directions):
            label = "missing_different_slice"
        else:
            label = "both_available"
        score = (len(good), n, L[x], w, x)
        if label not in samples or samples[label][0] > score:
            samples[label] = (score, {
                "w_word": "".join(map(str, word[w])), "w": W[w], "x": W[x],
                "Lx": L[x], "dx": deg[x], "interval_size": len(V),
                "tagged_(positions,z,E,O,dz)": [
                    (tuple(i+1 for i in P[k]), W[y], E, O, deg[y])
                    for k, y, E, O in tagged],
                "eligible_up_(window,length,degree)": [
                    (W[y], L[y], deg[y]) for k, y in up if M[y]]})
print("counts:", dict(C))
print("(own slice detector, different slice detector) per tagged edge:", dict(edge_classes))
print("same classification per distinct (w,x,tagged direction):", dict(slice_classes))
for label, (_, record) in samples.items():
    print(label, record)
```
