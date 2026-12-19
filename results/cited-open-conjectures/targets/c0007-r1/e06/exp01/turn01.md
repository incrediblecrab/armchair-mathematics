```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import importlib.util
import shutil
import time
import numpy as np

print("catalogue tools:", {x: shutil.which(x) for x in
      ("geng", "nauty-geng", "labelg", "nauty-labelg", "drat-trim", "g++")})
print("modules:", {x: importlib.util.find_spec(x) is not None
      for x in ("pynauty", "igraph", "pysat")}, flush=True)

# Start with cores H consisting of isolated vertices and one complete
# bipartite component. Using both maximal independent sets of H gives
# exactly the positive five-part pentagon blow-ups.
def red(a, b):
    return (a-b) % 5 in (2, 3)

def dihedral(s):
    return [tuple(s[(i+h*j) % 5] for j in range(5))
            for i in range(5) for h in (1, -1)]

sizes = []
for s in product(range(1, 9), repeat=5):
    if sum(s) != 19 or s != min(dihedral(s)):
        continue
    alpha = max(s[i]+s[(i+1) % 5] for i in range(5))
    deg = [s[(i+2) % 5]+s[(i-2) % 5] for i in range(5)]
    e = sum(a*b for a, b in zip(s, deg))//2
    if alpha <= 8 and 7 <= max(deg) <= 8 and e >= 66:
        sizes.append(s)
        print("pentagon survivor:", s, "edges", e, "alpha", alpha,
              "degree histogram", dict(Counter(d for a, d in zip(s, deg)
                                                for _ in range(a))), flush=True)

def longest(w):
    # row[i]: longest path starting i,j; col[j]: starting j,i.
    # Process gaps in increasing order so extensions are strictly inside.
    n = len(w)
    row, col = [1]*n, [1]*n
    for g in range(1, n):
        for i in range(n-g):
            j = i+g
            if not red(w[i], w[j]):
                x, y = 1+col[j], 1+row[i]
                row[i], col[j] = max(row[i], x), max(col[j], y)
    return max(row)

trav = (0, 8, 1, 7, 2, 6, 3, 5, 4)
def certificate(w):
    w = tuple(w)
    pairs = list(combinations(range(19), 2))
    E = {(i,j) for i,j in pairs if red(w[i], w[j])}
    tri = sum(all(e in E for e in combinations(t,2))
              for t in combinations(range(19),3))
    ap = 0
    for t in combinations(range(19),9):
        p = [t[k] for k in trav]
        ap += all(tuple(sorted((a,b))) not in E for a,b in zip(p,p[1:]))
    addable = sum(not any(tuple(sorted((i,k))) in E and
                          tuple(sorted((j,k))) in E for k in range(19))
                  for i,j in pairs if (i,j) not in E)
    mask = sum(1 << k for k,e in enumerate(pairs) if e in E)
    assert tri == ap == addable == 0
    print("WITNESS word", w, "red mask", hex(mask), "red edges", len(E),
          "red triangles / 969", tri, "blue AP9 / 92378", ap,
          "addable red edges", addable, "longest blue AP", longest(w), flush=True)

def block_search():
    for s in sizes:
        hist = Counter()
        for p in permutations(range(5)):
            w = tuple(i for i in p for _ in range(s[i]))
            m = longest(w)
            hist[m] += 1
            if m < 9:
                certificate(w)
                return True
        print("contiguous parts:", s, "longest AP histogram", sorted(hist.items()),
              flush=True)
    return False

@lru_cache(None)
def projection(counts):
    # On a triple of consecutive pentagon labels only 0--2 is red.
    n = sum(counts)
    words = []
    rem = list(counts)
    buf = bytearray(n)
    def gen(k):
        if k == n:
            words.append(bytes(buf))
            return
        for a in range(3):
            if rem[a]:
                rem[a] -= 1
                buf[k] = a
                gen(k+1)
                rem[a] += 1
    gen(0)
    W = np.frombuffer(b"".join(words), np.uint8).reshape(-1,n).T
    rows = np.ones(W.shape, np.uint8)
    cols = np.ones_like(rows)
    for g in range(1,n):
        for i in range(n-g):
            j = i+g
            blue = (W[i].astype(np.int16)-W[j].astype(np.int16))**2 != 4
            x = np.where(blue, cols[j]+1, 0)
            y = np.where(blue, rows[i]+1, 0)
            np.maximum(rows[i], x, out=rows[i])
            np.maximum(cols[j], y, out=cols[j])
    U = W[:, rows.max(axis=0) < 9]
    num = U.shape[1]
    masks = [[int.from_bytes(np.packbits(U[k] == a, bitorder="little").tobytes(),
                             "little") for a in range(3)] for k in range(n)]
    print("projection", counts, "allowed / total", num, "/", len(words), flush=True)
    return n, (1 << num)-1, masks

def order_search(s, seconds):
    T = [tuple((i+j)%5 for j in range(3)) for i in range(5)]
    tables = [projection(tuple(s[a] for a in t)) for t in T]
    affected = [[(i,t.index(a)) for i,t in enumerate(T) if a in t]
                for a in range(5)]
    sym = [tuple((i+h*j)%5 for j in range(5)) for i in range(5) for h in (1,-1)
           if all(s[j] == s[(i+h*j)%5] for j in range(5))]
    lo, hi = [0]*5, [v[0]-1 for v in tables]
    rem, w = list(s), [-1]*19
    nodes = [0]*20
    clock = time.monotonic()+seconds
    class Budget(Exception):
        pass
    def dfs(k, state):
        nodes[k] += 1
        if nodes[k] % 4096 == 0 and time.monotonic() > clock:
            raise Budget
        if k == 19:
            if longest(w) < 9:
                certificate(w)
                return True
            return False
        left = k % 2 == 0
        pos = k//2 if left else 18-k//2
        bound = lo if left else hi
        options = []
        for a in range(5):
            if not rem[a] or (k == 0 and a != min(p[a] for p in sym)):
                continue
            st = list(state)
            for i,b in affected[a]:
                st[i] &= tables[i][2][bound[i]][b]
                if not st[i]:
                    break
            else:
                options.append((sum(st[i].bit_count() for i,b in affected[a]),a,st))
        for _,a,st in sorted(options):
            rem[a] -= 1
            w[pos] = a
            for i,b in affected[a]:
                bound[i] += 1 if left else -1
            if dfs(k+1,st):
                return True
            for i,b in affected[a]:
                bound[i] -= 1 if left else -1
            rem[a] += 1
        return False
    try:
        found = dfs(0,[v[1] for v in tables])
        print("order search:", s, "WITNESS" if found else "exhausted",
              "nodes by depth", nodes, flush=True)
        return found
    except Budget:
        print("order search:", s, "partial only; nodes by depth", nodes, flush=True)
        return False

if not block_search():
    for s in sorted(sizes, key=lambda a: (max(a)-min(a),a)):
        if order_search(s, 55):
            break
```
