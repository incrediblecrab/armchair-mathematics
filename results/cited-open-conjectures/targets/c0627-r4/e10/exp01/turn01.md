```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
import shutil

# ID = x0 + 3*x1 + 9*x2 + 27*x3.
V = range(81)
digit = [tuple(x // 3**i % 3 for i in range(4)) for x in V]
add = [[sum((a+b) % 3 * 3**i for i, (a,b) in enumerate(zip(digit[x], digit[y])))
        for y in V] for x in V]
neg = [add[x][x] for x in V]
space = frozenset(V)

def lists(W):
    ordered = []
    def visit(r, p):
        if r <= 10:
            ordered.append(p)
        else:
            for u in (1, 2, 3):
                visit(r-3*u, p+(u,))
    visit(68-3*W, ())
    return ordered, sorted(set(tuple(sorted(p)) for p in ordered))

def layers(tokens):
    s = [set() for _ in range(13)]
    s[0].add(0)
    for i, a in enumerate(tokens):
        for j in range(min(i+1, 12), 0, -1):
            s[j].update(add[a][x] for x in s[j-1])
    return s

def block_test(p, holes):
    # Unknowns y_i = -b_i, so every subset sum must belong to its hole set.
    masses = {0}
    for u in p:
        masses |= {m+u for m in masses}
    if any(not holes[m] for m in masses if m):
        return "full", None
    p = tuple(sorted(p, key=lambda u: (len(holes[u]), u)))
    def search(i, sums, values):
        if i == len(p):
            return tuple(zip(p, values))
        u = p[i]
        # All previous subset sums are represented, including the empty subset.
        tests = sorted(sums, key=lambda mt: len(holes[mt[0]+u]))
        m, t = tests[0]
        for z in sorted(holes[m+u]):
            y = add[z][neg[t]]
            if all(add[y][v] in holes[n+u] for n,v in tests[1:]):
                more = {(n+u, add[y][v]) for n,v in sums}
                sol = search(i+1, sums | more, values+(y,))
                if sol is not None:
                    return sol
        return None
    sol = search(0, {(0,0)}, ())
    return ("sat" if sol is not None else "unsat"), sol

cube = [sum(x*3**i for i,x in enumerate(v)) for v in product((0,1), repeat=4)]
print("native compiler:", shutil.which("c++") or shutil.which("g++"))
for W in (14,15,16):
    ordered, ps = lists(W)
    print("W", W, "ordered", len(ordered), "multisets", len(ps), ps)
    stats, first = Counter(), None
    # Every fourteen-point subcap of the binary cube, modulo cube symmetries:
    # omit 0 and a vertex at each of the four possible Hamming distances.
    for dist in range(1,5):
        a = tuple(x for x in cube if x not in (0, sum(3**i for i in range(dist))))
        for doubles in combinations(a, W-14):
            s = layers(a+doubles)
            stats["profiles"] += 1
            if 0 in s[12]:
                continue
            stats["misses"] += 1
            holes = {m: space.difference(*(s[j] for j in (12-m,3-m) if 0 <= j <= W))
                     for m in range(1,9)}
            survived = False
            for p in ps:
                outcome, sol = block_test(p, holes)
                stats[outcome] += 1
                if sol is not None:
                    survived = True
                    if first is None:
                        first = (a, doubles, sol)
            stats["surviving profiles"] += survived
    print("fourteen-point cube pilot:", dict(stats), "first survivor (support,doubles,(u,-b)):", first)
```
