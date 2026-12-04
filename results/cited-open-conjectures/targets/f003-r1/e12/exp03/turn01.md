```python
from collections import Counter, deque
from itertools import combinations
from math import factorial, prod
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from subprocess import run
from sympy.utilities.iterables import partitions

gap = which("gap")
print("GAP:", gap, "Sage:", which("sage"), "libgap:", bool(find_spec("libgap")))
print("Local catalogue files:", [str(p) for pat in ("*primgrp*", "*prim*.json*", "*quandl*") for p in Path(".").glob(pat)])
if gap:
    r = run([gap, "-q", "-b"], input='Print("primgrp=",LoadPackage("primgrp")," NrPrimitiveGroups(65)=",NrPrimitiveGroups(65),"\\n"); QUIT;\n',
            text=True, capture_output=True, timeout=30)
    print(r.stdout, r.stderr)

# Independently scan the standard A_m and S_m, including all cycle types.
# In a faithful primitive action, C_G(s) contains the maximal stabilizer
# and is proper, hence equals the stabilizer: the action is the class action.
def permutation(m, cycles):
    g = list(range(m))
    for cycle in cycles:
        for i, x in enumerate(cycle):
            g[x] = cycle[(i + 1) % len(cycle)]
    return tuple(g)

def conjugate(g, x):
    y = [0] * len(x)
    for i, j in enumerate(g):
        y[j] = g[x[i]]
    return tuple(y)

def class_action(s, gens):
    elements, index, actions = [s], {s: 0}, [[] for g in gens]
    for x in elements:
        for g, a in zip(gens, actions):
            y = conjugate(g, x)
            if y not in index:
                index[y] = len(elements)
                elements.append(y)
            a.append(index[y])
    return elements, index, actions

def proper_block_size(actions):
    # Every block system is a union of undirected orbitals. Test the
    # connected component of 0 in each non-diagonal orbital graph.
    n = len(actions[0])
    seen = set()
    for b in range(1, n):
        if (0, b) in seen:
            continue
        queue = deque([(0, b)])
        seen.add((0, b))
        parent = list(range(n))
        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        while queue:
            i, j = queue.popleft()
            parent[root(i)] = root(j)
            for a in actions:
                h, k = a[i], a[j]
                pair = (h, k) if h < k else (k, h)
                if pair not in seen:
                    seen.add(pair)
                    queue.append(pair)
        size = sum(root(i) == root(0) for i in range(n))
        if size < n:
            return size
    return None

totals = Counter()
for m in range(5, 33):
    for typ in partitions(m):
        k = sum(typ.values())
        if k == m:
            continue
        odd = (m - k) % 2
        # An odd permutation normally generates S_m; a nonidentity
        # even permutation normally generates A_m but not S_m.
        symmetric = bool(odd)
        split = not symmetric and all(i % 2 and a == 1 for i, a in typ.items())
        z = prod(i**a * factorial(a) for i, a in typ.items())
        n = factorial(m) // z // (2 if split else 1)
        if not (65 <= n <= 513 and n % 4 == 1):
            continue
        assert not split  # A split centralizer has odd order, hence even index in A_m.
        lengths = sorted(i for i, a in typ.items() for _ in range(a))
        cycles, off = [], 0
        for i in lengths:
            cycles.append(tuple(range(off, off+i)))
            off += i
        s = permutation(m, cycles)
        if symmetric:
            gens = [permutation(m, [(0, 1)]), permutation(m, [tuple(range(m))])]
        else:
            gens = [permutation(m, [(0, 1, 2)]),
                    permutation(m, [tuple(range(0 if m % 2 else 1, m))])]
        elements, index, actions = class_action(s, gens)
        assert len(elements) == n
        block = proper_block_size(actions)
        row = [index[conjugate(y, s)] for y in elements]
        assert row[0] == 0
        image = len(set(row))
        collision = next(((j, row.index(v), v) for j, v in enumerate(row) if row.index(v) < j), None)
        print(f"{'S' if symmetric else 'A'}{m}", "cycle_counts", dict(sorted(typ.items())),
              "n", n, "proper_block", block, "row_image", image, "collision(indices)", collision)
        totals["classes"] += 1
        totals["primitive"] += block is None
        totals["primitive_latin"] += block is None and image == n
print("Standard alternating/symmetric family, 5 <= m <= 32:", dict(totals))
```
