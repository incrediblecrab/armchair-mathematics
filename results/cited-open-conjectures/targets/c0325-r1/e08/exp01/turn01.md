```python
from pathlib import Path
import tempfile, pickle, sys, time
from collections import Counter

print("Existing candidate data:", sorted({p.name for pat in ("*3968*", "*pair*", "*.pkl", "*.npz") for p in Path.cwd().glob(pat) if p.is_file()}))
work = Path(tempfile.mkdtemp(prefix="sweep19_", dir=".")).resolve()
print("Work directory:", work.name, flush=True)

src = r'''
from itertools import combinations
from functools import lru_cache

M = [tuple(i for i in range(10) if x >> i & 1) for x in range(1024)]

def canon(n, L, autos=False):
    S = set(L)
    inc = [[x for x in L if x >> i & 1] for i in range(n)]
    twin = list(range(n))
    for j in range(n):
        for i in range(j):
            if twin[i] != i or len(inc[i]) != len(inc[j]):
                continue
            ij = (1 << i) | (1 << j)
            if all(x >> j & 1 or x ^ ij in S for x in inc[i]):
                twin[j] = i
                break
    orders = []
    best = None
    def visit(P):
        nonlocal best
        while True:
            weight = [0]*n
            for k, cell in enumerate(P):
                for i in cell:
                    weight[i] = 1 << (4*k)
            val = {x: sum(weight[i] for i in M[x]) for x in L}
            Q = []
            for cell in P:
                if len(cell) == 1:
                    Q.append(cell)
                else:
                    buckets = {}
                    for i in cell:
                        key = tuple(sorted(val[x] for x in inc[i]))
                        buckets.setdefault(key, []).append(i)
                    Q.extend(buckets[k] for k in sorted(buckets))
            if len(Q) == len(P):
                break
            P = Q
        choices = [(len(cell), k) for k, cell in enumerate(P)
                   if any(twin[i] != twin[cell[0]] for i in cell)]
        if choices:
            _, k = min(choices)
            seen = set()
            for i in P[k]:
                if twin[i] not in seen:
                    seen.add(twin[i])
                    visit(P[:k] + [[i], [j for j in P[k] if j != i]] + P[k+1:])
            return
        order = tuple(i for cell in P for i in cell)
        bit = [0]*n
        for k, i in enumerate(order):
            bit[i] = 1 << k
        key = tuple(sorted(sum(bit[i] for i in M[x]) for x in L))
        if best is None or key < best:
            best = key
            if autos:
                orders[:] = [order]
        elif autos and key == best:
            orders.append(order)
    visit([list(range(n))] if n else [])
    if not autos:
        return best
    gens = []
    first = orders[0]
    for order in orders[1:]:
        perm = list(range(n))
        for i,j in zip(first, order):
            perm[i] = j
        gens.append(tuple(perm))
    for j,i in enumerate(twin):
        if i != j:
            perm = list(range(n))
            perm[i],perm[j] = j,i
            gens.append(tuple(perm))
    return gens

def secants(n, L):
    covered = {((1 << i) | (1 << j)) for x in L for i,j in combinations(M[x], 2)}
    return tuple(sorted(set(L) | {((1 << i) | (1 << j)) for i,j in combinations(range(n), 2)
                                   if ((1 << i) | (1 << j)) not in covered}))

def extensions(n, L):
    A = secants(n, L)
    idx = {x:k for k,x in enumerate(A)}
    at = [[(k,x) for k,x in enumerate(A) if x >> i & 1] for i in range(n)]
    actions = []
    for g in canon(n, L, True):
        actions.append(tuple(1 << idx[sum(1 << g[i] for i in M[x])] for x in A))
    @lru_cache(None)
    def marks(rem):
        if not rem:
            return (0,)
        t = rem & -rem
        ways = list(marks(rem ^ t))
        for k,x in at[t.bit_length()-1]:
            if x & rem == x:
                ways.extend((1 << k) | y for y in marks(rem ^ x))
        return tuple(ways)
    todo = set(marks((1 << n)-1))
    marks.cache_clear()
    while todo:
        root = min(todo)
        todo.remove(root)
        stack = [root]
        while stack:
            a = stack.pop()
            bits = []
            while a:
                t = a & -a
                bits.append(t.bit_length()-1)
                a ^= t
            for g in actions:
                b = sum(g[k] for k in bits)
                if b in todo:
                    todo.remove(b)
                    stack.append(b)
        yield tuple(sorted(x | (1 << n) if root >> k & 1 else x
                           for k,x in enumerate(A) if root >> k & 1 or x.bit_count() >= 3))

def split_marked(L):
    p = 1 << 9
    groups = [x ^ p for x in L if x & p]
    used = sum(groups)
    groups.extend(1 << i for i in range(9) if not used >> i & 1)
    off = tuple(x for x in secants(9, tuple(x for x in L if not x & p) +
                                     tuple(g for g in groups if g.bit_count() >= 3))
                if not any(x & g == x for g in groups))
    return tuple(sorted(groups)), off
'''
(work / "incidence.py").write_text(src)
sys.path.insert(0, str(work))
from incidence import canon, extensions, split_marked

start = time.monotonic()
levels = [ [()] ]
for n in range(9):
    reps = {canon(n+1, child) for L in levels[-1] for child in extensions(n,L)}
    levels.append(sorted(reps))
    print("Unmarked", n+1, len(reps), flush=True)
with (work / "levels.pkl").open("wb") as f:
    pickle.dump(levels, f)

# Every off-p secant through i needs a different opposite-color owner.
# Unsafety of i needs two additional opposite-color points on one other line.
marked = []
raw = 0
for L in levels[9]:
    for child in extensions(9,L):
        raw += 1
        groups, off = split_marked(child)
        if max(sum(x >> i & 1 for x in off) for i in range(9)) > 7:
            continue
        marked.append((groups,off))
with (work / "marked.pkl").open("wb") as f:
    pickle.dump(marked, f)
print("Marked structures before/after point owner capacity:", raw, len(marked))
print("After capacity by largest marked pencil group:",
      sorted(Counter(max(g.bit_count() for g in G) for G,A in marked).items()))
print("Elapsed seconds:", round(time.monotonic()-start,1))
```
