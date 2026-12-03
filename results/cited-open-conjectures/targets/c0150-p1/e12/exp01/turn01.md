```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
import hashlib
import shutil
import tempfile
import time
import numpy as np
import sympy as sp

start = time.monotonic()
p = 2**61 - 1
inv = [0] + [pow(1 - 2**j, -1, p) for j in range(1, 30)]
assert sp.n_order(2, p) == 61

q = sp.symbols("q")
u = [None] + [1/(1-q**j) for j in range(1, 4)]
F3 = u[1]**3 - 2*u[1]*u[2] + u[3]
N3 = sp.cancel(F3 * (1-q)*(1-q**2)*(1-q**3))
assert N3 == q + q**2 + 4*q**3
assert sp.gcd(N3, sp.cyclotomic_poly(26, q)) == 1

# Rooted IDs are assigned in increasing order of size. A forest is a
# nonincreasing tuple of IDs, including repetitions.
size, key, H, children = [], [], [], []
end = [0]
def forests(w, cap):
    if w == 0:
        yield ()
        return
    for i in range(min(cap + 1, end[w])):
        for tail in forests(w - size[i], i):
            yield (i,) + tail

def product(f):
    a = [1]
    for i in f:
        b = H[i]
        t = [0]*(len(a) + len(b) - 1)
        for j, x in enumerate(a):
            for h, y in enumerate(b):
                t[j+h] += x*y
        a = [v % p for v in t]
    return a

def root_value(a):
    return sum(x*inv[j] for j, x in enumerate(a, 1)) % p

for s in range(1, 15):
    root_tag = {1: 1, 2: 32, 3: 1024}.get(s, 0)
    for f in forests(s-1, len(size)-1):
        a = product(f)
        children.append(f)
        size.append(s)
        key.append(root_tag + sum(key[i] for i in f))
        H.append([root_value(a)] + [(-x) % p for x in a])
    end.append(len(size))

assert np.diff(end).tolist() == [
    1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973
]

# Check the message calculation against edge inclusion-exclusion, without
# using the messages in the independent evaluator.
def edge_list(f):
    edges = []
    def visit(g, parent):
        for i in g:
            v = len(edges) + 1
            edges.append((parent, v))
            visit(children[i], v)
    visit(f, 0)
    return edges

def by_edges(edges):
    n = len(edges) + 1
    total = 0
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        def find(i):
            while i != parent[i]:
                i = parent[i]
            return i
        for j, (a, b) in enumerate(edges):
            if (mask >> j) & 1:
                parent[find(b)] = find(a)
        term = (-1)**mask.bit_count()
        for s in Counter(find(v) for v in range(n)).values():
            term = term*inv[s] % p
        total += term
    return total % p

for i in range(end[8]):
    assert H[i][0] == by_edges(edge_list(children[i]))

# An exact multiset census, without visiting 5.47 billion trees.
# key = leaves + 32*pendant_pairs + 1024*pendant_triples; no field can carry.
classes = Counter(zip(size, key))
dp = [Counter() for _ in range(29)]
dp[0][0] = 1
for (s, k), m in sorted(classes.items()):
    choices = [comb(m+r-1, r) for r in range(1 + 28//s)]
    for w in range(28-s, -1, -1):
        if not dp[w]:
            continue
        for r in range(1, 1 + (28-w)//s):
            dest = dp[w+r*s]
            for t, count in dp[w].items():
                dest[t+r*k] += count*choices[r]

def unpack(k):
    return k % 32, (k//32) % 32, k//1024

census = dp[28]
assert sum(census.values()) == 5469566585
per_leaf, per_lb = Counter(), Counter()
for k, n in census.items():
    l, b, c = unpack(k)
    per_leaf[l] += n
    per_lb[l,b] += n
print("rooted IDs:", len(size), "branch classes:", len(classes))
print("total:", sum(census.values()), "nonempty batches:", len(census))
print("largest batches:", [(unpack(k), n) for k,n in census.most_common(5)])
print("pairs before/after refining (l,b) by c:",
      sum(comb(n,2) for n in per_lb.values()), sum(comb(n,2) for n in census.values()))
print("counts by leaf number:", sorted(per_leaf.items()))

# Screen entire small leaf slices immediately, pooling all branch-size profiles.
by_sl = defaultdict(list)
for i, s in enumerate(size):
    by_sl[s, key[i] % 32].append(i)

def constrained(w, l, cap):
    if w == l:
        if w == 0 or cap >= 0:
            yield (0,)*w
        return
    if not 1 <= l < w or cap < 0:
        return
    for s in range(1, min(w, size[cap])+1):
        for h in range(max(1, l-(w-s)), min(l,s)+1):
            if (w == s) != (l == h):
                continue
            for i in by_sl[s,h]:
                if i > cap:
                    break
                for tail in constrained(w-s, l-h, i):
                    yield (i,) + tail

@lru_cache(None)
def code(i):
    return "(" + "".join(sorted(code(j) for j in children[i])) + ")"

for l, n in sorted(per_leaf.items()):
    if n > 20000:
        continue
    seen = defaultdict(dict)
    observed = Counter()
    checksum = ties = 0
    for f in constrained(28, l, len(size)-1):
        k = sum(key[i] for i in f)
        v = root_value(product(f))
        observed[k] += 1
        checksum = (checksum + v) % p
        if v in seen[k]:
            ties += 1
            print("TIE", unpack(k), v,
                  ["("+"".join(sorted(code(i) for i in g))+")" for g in (seen[k][v], f)])
        else:
            seen[k][v] = f
    assert observed == Counter({k:v for k,v in census.items() if k % 32 == l})
    print("screened leaf slice:", l, "trees:", n, "ties:", ties, "residue sum mod p:", checksum)

# Reusable private catalog for the large batches. A row is 32 little-endian
# uint64s: size, key, 15 message slots, then 1-based child IDs padded by zero.
work = Path(tempfile.mkdtemp(prefix="ps29-")).resolve()
rows = np.zeros((len(size), 32), dtype="<u8")
for i, s in enumerate(size):
    rows[i, :2] = s, key[i]
    rows[i, 2:3+s] = H[i]
    rows[i, 17:17+len(children[i])] = [j+1 for j in children[i]]
rows.tofile(work/"roots.bin")
np.asarray(sorted(census.items()), dtype="<u8").tofile(work/"batches.bin")
print("catalog:", str(work), "roots SHA256:", hashlib.sha256(rows.tobytes()).hexdigest())
print("native compiler:", shutil.which("c++") or shutil.which("g++") or shutil.which("clang++"))
print("elapsed seconds:", round(time.monotonic()-start, 2))
```
