```python
from collections import Counter
from functools import cache
from itertools import accumulate
from random import Random

sign = tuple(1 if c == "+" else -1 for c in "----+++++--++-+")
m = len(sign)
T = tuple(accumulate(sign, initial=0))
L = tuple(3 * ((x + 4) // 5 - 1) for x in T)
floor = min(-sign[:t].count(-1) - L[t] for t in range(m + 1))

def search(rows, bound):
    x, y = rows
    px, py = (tuple(accumulate(row, initial=0)) for row in rows)
    deepest = 0

    @cache
    def visit(t, v, ux, rx, uy, ry):
        nonlocal deepest
        deepest = max(deepest, t)
        if t == m:
            return ()
        for a in ((0, 1, 2) if sign[t] > 0 else (1, 2, 0)):
            w = v + (sign[t] if a == 0 else 0)
            if w - L[t + 1] < bound:
                continue
            ax = ux + (x[t] if a == 1 else 0)
            bx = max(rx, -x[t] if a == 1 else x[t])
            ay = uy + (y[t] if a == 2 else 0)
            by = max(ry, -y[t] if a == 2 else y[t])
            if 5 * (ax + bx) < px[t + 1] or 5 * (ay + by) < py[t + 1]:
                continue
            suffix = visit(t + 1, w, ax, bx, ay, by)
            if suffix is not None:
                return (a,) + suffix
        return None

    path = visit(0, 0, 0, 0, 0, 0)
    visit.cache_clear()
    return path, deepest

def audit(rows, path, optimum):
    loads = [0, 0, 0]
    recipients = []
    reserve = [-L[0]]
    for t, a in enumerate(path):
        if a == 0:
            i = min(range(3), key=lambda j: sign[t] * loads[j])
            loads[i] += sign[t]
        else:
            i = a + 2
        recipients.append(i)
        reserve.append(sum(loads) - L[t + 1])
    assert min(reserve) == optimum
    min_slacks = []
    for i, row in enumerate((sign,) * 3 + rows):
        slacks = []
        for t in range(1, m + 1):
            owned = [row[k] for k in range(t) if recipients[k] == i]
            outside = [row[k] for k in range(t) if recipients[k] != i]
            repair = max([0] + [z for z in outside if z > 0]
                         + [-z for z in owned if z < 0])
            slacks.append(5 * (sum(owned) + repair) - sum(row[:t]))
        min_slacks.append(min(slacks))
    assert min(min_slacks[3:]) >= 0
    assert (min(min_slacks[:3]) >= 0) == (optimum >= 0)
    return tuple(i + 1 for i in recipients), reserve, min_slacks

groups = {}
examples = {}
first_block = Counter()
for seed in range(64):
    rng = Random(seed)
    rows = tuple(tuple(s * rng.choice((2, 3, 5, 7)) for s in sign)
                 for _ in range(2))
    blocked_at = 0
    for q in range(-L[0], floor - 1, -1):
        path, deepest = search(rows, q)
        if path is not None:
            checked = audit(rows, path, q)
            groups.setdefault(q, []).append(seed)
            examples.setdefault(q, (seed, rows, checked))
            first_block[q, blocked_at] += 1
            if q < 0:
                print("CANDIDATE", seed, "unit row repeated 3 times:", sign,
                      "named rows:", rows, "optimum:", q, flush=True)
            break
        blocked_at = deepest + 1
    else:
        print("CANDIDATE: no named-fair history", seed, sign, rows, flush=True)

print("T:", T, "L:", L)
print("Optimum -> seeds:", dict(sorted(groups.items())))
print("(Optimum, first impossible prefix at optimum+1) -> count:",
      dict(sorted(first_block.items())))
for q in sorted(examples):
    seed, rows, (a, reserve, slack) = examples[q]
    print("Optimum", q, "example seed", seed, "named rows", rows,
          "recipients (1-based)", a, "reserves", reserve,
          "minimum nonempty-prefix scaled slack per original row", slack)
```
