```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from time import monotonic

# Boundary order: pole A, path endpoint L, pole B, path endpoint R.
# Vertex 4 is the path midpoint; 5..8 guard the four bounded triangles.
triangles = [(p, x, 4) for p in (0, 2) for x in (1, 3)]
adj = [set() for _ in range(9)]
for g, tri in enumerate(triangles, 5):
    for i, u in enumerate((*tri, g)):
        for v in (*tri, g)[:i]:
            adj[u].add(v)
            adj[v].add(u)

def good(c, v):
    return len({c[u] for u in adj[v]}) >= min(3, len(adj[v]))

base = {}
for b in product(range(4), repeat=4):
    if tuple(dict.fromkeys(b)) != tuple(range(len(set(b)))):
        continue
    internal = full = 0
    for z in product(range(4), repeat=5):
        c = b + z
        if all(good(c, v) for v in range(4, 9)):
            internal += 1
            full += all(good(c, v) for v in range(4))
    if internal:
        base[b] = (internal, full)
print("base pattern: (#interior-valid, #all-valid), fixed color labels:", base, flush=True)
assert set(base) == {(0,1,0,1), (0,1,0,2), (0,1,2,1)}
assert all(full for _, full in base.values())

# A byte is 32*color + open-neighbor mask + 16*[degree==2].
# Mask 15 also represents every mask already containing three colors.
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
pal = tuple(permutations(range(4)))
trans = {}
for p in pal:
    remap = [sum(1 << p[i] for i in range(4) if m >> i & 1) for m in range(16)]
    trans[p] = bytes(32*p[x >> 5] + (x & 16) + remap[x & 15] for x in range(128)) + bytes(128)
choices = {}
for p in pal:
    for n in range(1, 5):
        choices.setdefault(p[:n], set()).add(trans[tuple(p.index(i) for i in range(4))])

@lru_cache(120000)
def norm(r):
    order = tuple(dict.fromkeys(x >> 5 for x in r))
    return min(r.translate(t) for t in choices[order])

@lru_cache(95000)
def step(r, k):
    arc = r[:k]
    seen = 0
    for x in arc:
        seen |= 1 << (x >> 5)
    newinfo = sat[seen] + 16*(k == 2)
    out = set()
    for c in range(4):
        bit = 1 << c
        if any(sat[(x & 15) | bit] != 15 for x in arc[1:-1]):
            continue
        def upd(x):
            return (x & 96) + sat[(x & 15) | bit]
        # Start the new boundary at the new vertex and retain its orientation.
        row = bytes([32*c + newinfo, upd(arc[-1])]) + r[k:] + bytes([upd(arc[0])])
        out.add(norm(row))
    return tuple(out)

@lru_cache(95000)
def accepting(r):
    return all((x & 15).bit_count() >= (2 if x & 16 else 3) for x in r)

initial = frozenset(bytes(32*c+15 for c in b) for b in base)
front = {initial: ((), 1)}
start = monotonic()
for depth in range(1, 7):
    nxt = {}
    tested = 0
    least = None
    interrupted = False
    for t, (word, multiplicity) in front.items():
        w = len(next(iter(t)))
        for s in range(w):
            rotated = [r[s:]+r[:s] for r in t]
            for k in range(2, w+1):
                if not 4 <= w+3-k <= 6:
                    continue
                u = frozenset(q for r in rotated for q in step(r, k))
                a = sum(map(accepting, u))
                tested += multiplicity
                if least is None or a < least[0]:
                    least = (a, word+((s,k),), len(u))
                if not a:
                    print("REJECTING WORD", least, flush=True)
                    raise SystemExit
                old = nxt.get(u)
                nxt[u] = (old[0], old[1]+multiplicity) if old else (word+((s,k),), multiplicity)
        if monotonic()-start > 115 or len(nxt) > 16000:
            interrupted = True
            break
    print("depth", depth, "complete", not interrupted, "words", tested,
          "distinct ordered tables by width", dict(Counter(len(next(iter(t))) for t in nxt)),
          "min (#terminal rows modulo palette, example word, #rows)", least, flush=True)
    if interrupted:
        break
    front = nxt
```
