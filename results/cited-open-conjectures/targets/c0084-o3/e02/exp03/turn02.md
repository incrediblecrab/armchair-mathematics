```python
from collections import Counter
from functools import cache

# Independent word-level check: use braid moves for equality, then saturate
# Bruhat covers upward. No root matrices or subword-interval bitsets are reused.
L = 12
braids = (("aba", "bab"), ("acacac", "cacaca"), ("bcbcbc", "cbcbcb"))
moves = braids + tuple((b, a) for a, b in braids)
representative, descent_prefix = {}, {}

def canonical_reduced(w):
    if w in representative:
        return representative[w]
    seen, todo = {w}, [w]
    while todo:
        v = todo.pop()
        for a, b in moves:
            i = v.find(a)
            while i >= 0:
                u = v[:i] + b + v[i+len(a):]
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
                i = v.find(a, i+1)
    rep = min(seen)
    for v in seen:
        representative[v] = rep
    descent_prefix[rep] = {v[-1]: v[:-1] for v in seen if v}
    return rep

canonical_reduced("")

@cache
def step(w, s):
    prefix = descent_prefix[w].get(s)
    if prefix is not None:
        return canonical_reduced(prefix)
    return canonical_reduced(w + s)

@cache
def product(raw):
    w = ""
    for s in raw:
        w = step(w, s)
    return w

levels = [[""]]
for d in range(L):
    levels.append(sorted({v for w in levels[-1] for s in "abc"
                          if len(v := step(w, s)) == d+1}))
ball = [w for level in levels for w in level]
index = {w: i for i, w in enumerate(ball)}
upper = {w: 1 << i for w, i in index.items()}
for w in reversed(ball):
    for j in range(len(w)):
        v = product(w[:j] + w[j+1:])
        if len(v) == len(w)-1:
            upper[v] |= upper[w]

shape = ("", "a", "b", "ab", "ba", "aba")
seen_H = {frozenset(shape)}
stats = Counter()
levelmask = [sum(1 << index[w] for w in level) for level in levels]
joint_by_length = Counter()
first_bad = example = None
joint_tops = 0

for g in ball:
    if len(g) > 3:
        break
    if any(len(step(g, s)) < len(g) for s in "ab"):
        continue
    H = tuple(product(g + h + g[::-1]) for h in shape)
    if frozenset(H) in seen_H:
        continue
    seen_H.add(frozenset(H))
    counts = Counter()
    for y in ball:
        if len(y) > 5:
            break
        orbit = tuple(product(h + y) for h in H)
        assert len(set(orbit)) == 6 and orbit[0] == y
        # The Bruhat minimum is below each other orbit member, hence is
        # equivalently the unique shortest of all six, an independent minimum test.
        if not all(len(y) < len(z) for z in orbit[1:]):
            continue
        _, ry, sy, u, v, apex = orbit
        counts["minima"] += 1
        counts["both_in_ball"] += int(u in upper and v in upper)
        U, V, P = (upper.get(z, 0) for z in (u, v, apex))
        joint = U & V
        assert not (P & ~joint)
        bad = joint & ~P
        counts["pairs_with_common_top"] += bool(joint)
        counts["common_top_incidences"] += joint.bit_count()
        counts["exactly_one_arm_incidences"] += (U ^ V).bit_count()
        counts["missing_apex_incidences"] += bad.bit_count()
        joint_tops |= joint
        for d, mask in enumerate(levelmask):
            joint_by_length[d] += (joint & mask).bit_count()
        if bad and first_bad is None:
            first_bad = (g, y, u, v, apex, ball[(bad & -bad).bit_length()-1])
        if y and apex in upper:
            strict = joint & P & ~(1 << index[apex])
            if strict:
                w = ball[(strict & -strict).bit_length()-1]
                item = (len(w), w, g, y, ry, sy, u, v, apex)
                if example is None or item < example:
                    example = item
    stats.update(counts)
    print("g", g, dict(counts))

print("sphere sizes:", list(map(len, levels)), "total tops:", len(ball))
print("totals:", dict(stats))
print("distinct tops containing both arms:", joint_tops.bit_count())
print("both-arm incidences by top length:", sorted((d, n) for d, n in joint_by_length.items() if n))
print("first five-vertex slice (g,y,rsy,sry,apex,w):", first_bad)
print("shortest strict common-top example with y != e (length,w,g,y,ry,sy,rsy,sry,apex):", example)
```
