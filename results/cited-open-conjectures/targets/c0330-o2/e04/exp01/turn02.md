```python
import pickle
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter

with open("p5m9_root_profiles.pkl", "rb") as f:
    profiles = pickle.load(f)

pairs = list(combinations(range(5), 2))
bit = {p: 1 << i for i, p in enumerate(pairs)}
patterns = set()
for p in permutations(range(5)):
    h = 1023 ^ sum(bit[tuple(sorted(e))] for e in zip(p, p[1:]))
    patterns.add(h)
    patterns.update(h ^ b for b in bit.values() if h & b)

@lru_cache(None)
def matching(known, required, slack):
    return tuple(h for h in patterns
                 if h & known == required and 6 - h.bit_count() <= slack)

def inside(A, M):
    return sum((a & M).bit_count() for i, a in enumerate(A) if M >> i & 1) // 2

def repair_boxes(profile, x):
    s, E, A, B, allowed, _, P = profile
    d = len(A)
    w = E - 6 - inside(A, (1 << d) - 1) - inside(B, 63)
    boxes = set()
    for T, U in P[x]:
        R = [i for i in range(6) if not T >> i & 1]
        V = [j for j in range(d) if not U >> j & 1]
        Vmask = ((1 << d) - 1) ^ U
        slack = 31 - E - inside(B, T) - inside(A, U)
        if slack < 0:
            continue

        # Labels 0=root, 1..6=X, 7 onward=D. The only undetermined
        # edges of Q are between surviving X and surviving D.
        vertices = [0] + [1+i for i in R] + [7+j for j in V]
        fixed = {(0, 1+i) for i in R if i != x}
        fixed.update((1+i, 1+j) for i, j in combinations(R, 2) if B[i] >> j & 1)
        fixed.update((7+i, 7+j) for i, j in combinations(V, 2) if A[i] >> j & 1)
        active = {i for e in fixed for i in e}
        if len(active) > 5:
            continue
        for extra in combinations(sorted(set(vertices) - active), 5 - len(active)):
            Y = sorted(active.union(extra))
            edges = [(Y[i], Y[j]) for i, j in pairs]
            unknown = [(a-1, b-7, 1 << k) for k, (a, b) in enumerate(edges)
                       if 1 <= a <= 6 and b >= 7]
            known = 1023 ^ sum(z for _, _, z in unknown)
            required = sum(1 << k for k, e in enumerate(edges) if e in fixed)
            for h in matching(known, required, slack):
                left = slack - (6 - h.bit_count())
                needs = [0]*6
                for i, j, z in unknown:
                    if h & z:
                        needs[i] |= 1 << j

                rows = []
                for i in range(6):
                    if T >> i & 1:
                        # Degree deficit at i plus its cut edges internal to O.
                        row = tuple(m for m in allowed[i] if
                                    5 - B[i].bit_count() - m.bit_count()
                                    + (m & U).bit_count() <= left)
                    else:
                        row = tuple(m for m in allowed[i] if m & Vmask == needs[i])
                    if not row:
                        break
                    rows.append(row)
                if len(rows) != 6:
                    continue
                if not (sum(min(map(int.bit_count, row)) for row in rows) <= w
                        <= sum(max(map(int.bit_count, row)) for row in rows)):
                    continue

                cost = sum(min(5 - B[i].bit_count() - m.bit_count()
                               + (m & U).bit_count() for m in rows[i])
                           for i in range(6) if T >> i & 1)
                for j, a in enumerate(A):
                    hi = a.bit_count() + sum(any(m >> j & 1 for m in row) for row in rows)
                    lo = a.bit_count() + sum(all(m >> j & 1 for m in row) for row in rows)
                    if hi == 0 or lo > 6:
                        break
                    if U >> j & 1:
                        cost += max(0, 6 - hi)
                else:
                    if cost <= left:
                        boxes.add(tuple(rows))
    return boxes

stats = {}
survivors = []
for k, profile in enumerate(profiles):
    s, E, A, B, allowed, first, P = profile
    c = stats.setdefault(s, Counter())
    c["profiles"] += 1
    constraints = {}
    for x in sorted(range(6), key=lambda x: len(P[x])):
        boxes = repair_boxes(profile, x)
        if not boxes:
            break
        constraints[x] = tuple(sorted(boxes))
        if x == first:
            c["first_repair_feasible"] += 1
    else:
        survivors.append((k, constraints))
        c["all_six_individually_feasible"] += 1
        c["boxes_across_six"] += sum(map(len, constraints.values()))

for s in range(4, 15):
    print(s, dict(stats.get(s, {})))
with open("p5m9_repair_boxes.pkl", "wb") as f:
    pickle.dump(survivors, f)
print("profiles for joint cut assignment:", len(survivors))
```
