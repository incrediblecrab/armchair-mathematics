```python
import hashlib
import math
import shutil
import subprocess
import time
from functools import lru_cache
from operator import mul

import networkx as nx
import numpy as np

def experiment(n):
    start = time.monotonic()
    p = 998244353
    expected = {18: 123867, 19: 317955, 20: 823065}[n]
    inv = tuple(tuple(pow(1 - pow(q, k, p), -1, p) for k in range(1, n + 1))
                for q in (3, 9))
    dot = getattr(math, "sumprod", lambda a, b: sum(map(mul, a, b)))
    gen = shutil.which("gentreeg") or shutil.which("nauty-gentreeg")

    def trees():
        if gen is None:
            yield from nx.nonisomorphic_trees(n)
        else:
            with subprocess.Popen([gen, "-q", "-s", str(n)], stdout=subprocess.PIPE) as proc:
                for line in proc.stdout:
                    line = line.strip()
                    if line and line != b">>sparse6<<":
                        yield nx.from_sparse6_bytes(line)
                if proc.wait():
                    raise RuntimeError(f"gentreeg exited with status {proc.returncode}")

    leaf = (1, ())
    def rooted(adj, v, parent):
        if parent is not None and len(adj[v]) == 1:
            return leaf
        kids = tuple(sorted(rooted(adj, w, v) for w in adj[v] if w != parent))
        return 1 + sum(c[0] for c in kids), kids

    @lru_cache(16384)
    def poly(kids):
        if not kids:
            return ((1,), (1,))
        out = []
        for f, h in zip(poly(kids[:-1]), factor(kids[-1])):
            a = [0] * (len(f) + len(h) - 1)
            for j, y in enumerate(h):
                for i, x in enumerate(f):
                    a[i+j] += x*y
            out.append(tuple(x % p for x in a))
        return tuple(out)

    @lru_cache(16384)
    def factor(child):
        return tuple((dot(f, u[:len(f)]) % p,) + tuple(-x % p for x in f)
                     for f, u in zip(poly(child[1]), inv))

    @lru_cache(16384)
    def moments(child):
        return tuple(tuple(dot(h, u[i:i+len(h)]) % p for i in range(n-child[0]))
                     for h, u in zip(factor(child), inv))

    def signature(tree):
        size, kids = rooted(tree.adj, 0, None)
        assert size == n
        return tuple(dot(f, m) % p
                     for f, m in zip(poly(kids[:-1]), moments(kids[-1])))

    star, path = [], []
    for u in inv:
        star.append(sum((-1)**j * math.comb(n-1, j) * pow(u[0], n-1-j, p) * u[j]
                        for j in range(n)) % p)
        a = [1]
        for s in range(1, n+1):
            a.append(sum((-1)**(k-1) * u[k-1] * a[s-k]
                         for k in range(1, s+1)) % p)
        path.append(a[n])
    assert signature(nx.star_graph(n-1)) == tuple(star)
    assert signature(nx.path_graph(n)) == tuple(path)

    keys = np.empty(expected, dtype=np.uint64)
    count = 0
    for tree in trees():
        x, y = signature(tree)
        keys[count] = p*x + y
        count += 1
    assert count == expected, (count, expected)

    order = np.argsort(keys)
    sorted_keys = keys[order]
    ties = np.flatnonzero(sorted_keys[:-1] == sorted_keys[1:])
    print("order:", n, "generator:", gen or "NetworkX WROM", "trees:", count)
    print("distinct at q=3:", np.unique(keys // np.uint64(p)).size,
          "distinct at q=9:", np.unique(keys % np.uint64(p)).size,
          "distinct pairs:", count-len(ties))
    print("star:", tuple(star), "path:", tuple(path))
    print("SHA256 of sorted little-endian uint64 (p*S(3)+S(9)):",
          hashlib.sha256(sorted_keys.astype("<u8", copy=False).tobytes()).hexdigest())
    print("elapsed seconds:", round(time.monotonic()-start, 2), flush=True)

    if len(ties):
        wanted = set(map(int, order[np.union1d(ties, ties+1)]))
        for i, tree in enumerate(trees()):
            if i in wanted:
                def encode(v, parent):
                    return "(" + "".join(sorted(encode(w, v) for w in tree[v]
                                                if w != parent)) + ")"
                print("TIE", divmod(int(keys[i]), p),
                      min(encode(v, None) for v in tree))

experiment(19)
```
