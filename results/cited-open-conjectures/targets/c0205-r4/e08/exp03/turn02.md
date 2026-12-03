```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter

V = tuple(range(16))
P, Q, R = set(V[:7]), set(V[7:14]), set(V[14:])
a, b = 14, 15
F = set(permutations(range(3), 2)) | set(permutations(range(7, 10), 2))
F.update([(0, 7), (1, a), (a, 8), (2, b), (b, 9)])
A = {(i, j) for i in V for j in V if i != j and
     ((i, j) in F or (i not in (0, 1, 2) and j not in (7, 8, 9)
                       and not (i in P and j in Q)))}
assert F <= A and len(A) == 160

# If all 16 heavy arcs have witnesses, Lemma 2.1 makes the head sides
# disjoint at a common tail. At a tail of heavy degree d they exclude
# that tail and its 4-d nonheavy out-neighbors, so their budget is 11+d.
# Dually the tail sides at each head have budget 11+d. For each arc
# the two sides together spend 14. Even an isolate is charged its budget.
slack = 18 * 11 + 2 * 16 - 16 * 14
assert slack == 6 and 11 > slack  # no heavy isolates

def local(ab, ba, reverse):
    fixed = F.copy()
    allowed = A.copy()
    for e, val in [((a, b), ab), ((b, a), ba)]:
        if val:
            fixed.add(e)
        else:
            allowed.remove(e)
    if reverse:
        fixed = {(j, i) for i, j in fixed}
        allowed = {(j, i) for i, j in allowed}
    lowtail, lowhead = (Q, P) if reverse else (P, Q)
    highhead = set(V) - lowhead
    hightail = set(V) - lowtail
    req = [{j for i, j in fixed if i == w} for w in V]
    opt = [{j for i, j in allowed if i == w} for w in V]
    count = Counter()

    # Exhaust every assignment of the outgoing rows on X when u is a
    # heavy-tail leaf, its sole heavy arc uv is the sole crossing, and
    # |X| <= 3. No unspecified row is assumed complete.
    for u in sorted(hightail):
        rest = set(V) - {u}
        for size in (1, 2, 3):
            for others in combinations(sorted(rest), size - 1):
                X = {u, *others}
                for sep in combinations(sorted(rest-X), 2):
                    XS = X.union(sep)
                    innerQ = sorted(opt[u] & lowhead & XS)
                    targets = (opt[u] & highhead) - XS
                    if len(innerQ) < 3 or not targets:
                        continue
                    choices = []
                    for w in others:
                        degree = 4 if w in hightail else 3
                        choices.append([set(c) for c in combinations(sorted(opt[w] & XS), degree)
                                        if req[w].issubset(c)
                                        and (w in lowtail or highhead.intersection(c))])
                    for tailrows in product(*choices):
                        hh = [row & highhead for w, row in zip(others, tailrows)
                              if w in hightail]
                        # Two high tails sharing two heavy heads would make
                        # a 4-cycle, prohibited by the heavy-forest lemma.
                        if any(len(s & t) >= 2 for s, t in combinations(hh, 2)):
                            continue
                        for q3 in combinations(innerQ, 3):
                            for v in targets:
                                if not req[u] <= set(q3) | {v}:
                                    continue
                                count[size] += 1
                                # Every size-3 witness forces two OTHER
                                # leaves at one common center different
                                # from v. Test this; do not assume it.
                                if not (len(hh) == 2 and hh[0] == hh[1]
                                        and len(hh[0]) == 1 and v not in hh[0]):
                                    count["violations"] += 1
                                    if count["violations"] == 1:
                                        print("failed implication:", ab, ba, reverse,
                                              u, v, X, sep, q3, tailrows)
    return tuple(count[i] for i in (1, 2, 3, "violations"))

for shard in product(range(2), repeat=2):
    for rev in (False, True):
        result = local(*shard, rev)
        print("local shard", shard, "leaf", "head" if rev else "tail",
              "(size1,size2,size3,violations)", result, flush=True)
        assert result[0] == result[1] == result[3] == 0

# A tail leaf spends slack |X|-2; dually a head leaf spends |Y|-2.
# For one polarity, group leaves by their neighbor (center). A leaf in
# group i can cost just one slack unit ONLY if a different group has
# size >= 2, by the exhaustively tested implication above.
leaf_counts = {d.count(1) for d in combinations_with_replacement(range(1, 5), 9)
               if sum(d) == 16}
lower = {}
for L in sorted(leaf_counts):
    cases = []
    for ng in range(1, L + 1):
        for groups in combinations_with_replacement(range(1, 5), ng):
            if sum(groups) != L:
                continue
            extra = sum(z for i, z in enumerate(groups)
                        if not any(w >= 2 for j, w in enumerate(groups) if j != i))
            cases.append((L + extra, groups))
    lower[L] = min(cases)[0]
print("minimum required leaf slack by leaf count in one polarity:", lower)
print("minimum required across both polarities:", 2 * min(lower.values()),
      "available:", slack)
assert 2 * min(lower.values()) > slack

# Independent direct-definition recheck of all four earlier incumbents.
examples = [
 [134,16389,32771,32864,32864,32774,7,792,736,8584,22544,17456,19472,6216,9480,12801],
 [134,16389,32771,98,32864,84,56,8961,664,4481,18442,53252,44032,120,13568,19968],
 [134,16389,32771,22,7,16464,49168,49920,664,2440,14368,5216,8296,7200,41280,1545],
 [134,16389,32771,112,16389,32840,7,1800,17032,1416,34864,4208,10288,7232,45312,25090]
]
Slist = [set(s) for k in range(3) for s in combinations(V, k)]
def bfs(rows, s, u, omit=None):
    seen, todo = {u}, [u]
    while todo:
        i = todo.pop()
        for j in rows[i] - seen - s:
            if (i, j) != omit:
                seen.add(j)
                todo.append(j)
    return seen

for shard, masks in zip(product(range(2), repeat=2), examples):
    rows = [{j for j in V if m >> j & 1} for m in masks]
    edges = {(i,j) for i in V for j in rows[i]}
    assert F <= edges <= A and ((b in rows[a]), (a in rows[b])) == shard
    assert [len(r) for r in rows] == [3]*7+[4]*9
    assert [sum(j in r for r in rows) for j in V] == [4]*7+[3]*7+[4]*2
    passed = sum(all(len(bfs(rows, s, u)) == 16-len(s) for u in set(V)-s)
                 for s in Slist)
    heavy = {(i,j) for i,j in edges if i not in P and j not in Q}
    critical = set()
    for i,j in edges:
        if any(j not in bfs(rows, s, i, (i,j)) for s in Slist if i not in s and j not in s):
            critical.add((i,j))
    print("verified", shard, "deletions", passed, "of", len(Slist),
          "critical", len(critical), "of", len(edges),
          "critical heavy", sorted(critical & heavy), "of", len(heavy))
    assert passed == 137 and len(heavy) == 16 and edges-heavy <= critical
```
