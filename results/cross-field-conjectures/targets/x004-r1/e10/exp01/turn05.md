```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from random import Random
from typing import NamedTuple

# Independent full-report audit: find eight-move closures using only actual
# allocation-changing edges. Do not filter by parity, overlap, or utility.
m = 12
full = (1 << m) - 1
ident = tuple(range(m))
rng = Random(31512085)
roots = [(ident, ident)]
for k in (3, 5, 8, 12, 18, 30):
    p = list(ident)
    for _ in range(k):
        j = rng.randrange(m-1)
        p[j], p[j+1] = p[j+1], p[j]
    roots.append((ident, tuple(p)))
for _ in range(24):
    roots.append((ident, tuple(rng.sample(ident, m))))
roots = list(dict.fromkeys(roots))

class Edge(NamedTuple):
    i: int
    cut: int
    pair: int
    size: int
    before: int
    after: int
    won: int
    lost: int

def inv(e):
    return Edge(e.i, e.cut, e.pair, e.size, e.after, e.before, e.lost, e.won)

counts = defaultdict(Counter)
example = None
def audit(root):
    global example
    nodes = {}
    def node(i, p, mask):
        key = (i,) + tuple(tuple(x for x in r if (mask >> x) & 1) for r in p)
        return nodes.setdefault(key, len(nodes))

    @lru_cache(None)
    def rr(p):
        seen = a = 0
        picks = []
        idx = [0, 0]
        for t in range(m):
            i = t & 1
            r = p[i]
            while seen & (1 << r[idx[i]]):
                idx[i] += 1
            x = r[idx[i]]
            seen |= 1 << x
            if i == 0:
                a |= 1 << x
            picks.append(x)
        return a, tuple(picks)

    @lru_cache(None)
    def neighbors(p):
        a, picks = rr(p)
        out = []
        for i in range(2):
            r, opp = p[i], p[i^1]
            for j in range(m-1):
                x, y = r[j:j+2]
                alt = r[:j] + (y,x) + r[j+2:]
                q = (alt, opp) if i == 0 else (opp, alt)
                b, other = rr(q)
                if a == b:
                    continue
                t = next(h for h in range(m) if picks[h] != other[h])
                rem = full ^ sum(1 << v for v in picks[:t])
                # Compare the actual remaining set with the suffix formula.
                opp_cut = min(opp.index(x), opp.index(y))
                suffix = set(r[j:]).intersection(opp[opp_cut:])
                assert t % 2 == i and {picks[t], other[t]} == {x,y}
                assert rem == sum(1 << v for v in suffix)
                won, lost = (b & ~a, a & ~b) if i == 0 else (a & ~b, b & ~a)
                out.append((q, Edge(i, j, (1<<x)|(1<<y), m-t,
                                    node(i,p,rem), node(i,q,rem), won,lost)))
        return tuple(out)

    half = defaultdict(list)
    def walk(path, edges):
        if len(edges) == 4:
            half[path[-1]].append((frozenset(path[1:-1]), edges))
            return
        for q, e in neighbors(path[-1]):
            if q not in path:
                walk(path+(q,), edges+(e,))
    walk((root,), ())
    for arrivals in half.values():
        for (u, a), (v, b) in combinations(arrivals, 2):
            if not u.isdisjoint(v):
                continue
            n = sum(e.i for e in a+b)
            split = min(n,8-n)
            if split == 0:
                continue
            assert split in (2,4)
            es = a + tuple(inv(e) for e in reversed(b))
            ct = counts[split]
            ct["rooted unoriented simple closures"] += 1
            least = min(e.size for e in es)
            kinds = set()
            for h,e in enumerate(es):
                if e.size != least:
                    continue
                shared = any((f.i,f.pair) != (e.i,e.pair) and f.pair & e.pair
                             for f in es)
                kinds.add(shared)
                if not shared:
                    undo = next(es[(h+k)%8] for k in range(1,8)
                                if (es[(h+k)%8].i,es[(h+k)%8].pair)==(e.i,e.pair))
                    assert (e.before,e.after,e.won,e.lost) == (
                        undo.after,undo.before,undo.lost,undo.won)
            ct["all minima isolated" if kinds=={False} else
               "all minima shared" if kinds=={True} else "mixed minima"] += 1
            conflicts = [(s,t) for s,t in combinations(range(8),2)
                         if (es[s].before,es[s].after)==(es[t].after,es[t].before)]
            for s,t in conflicts:
                assert (es[s].i,es[s].won,es[s].lost)==(es[t].i,es[t].lost,es[t].won)
            if not conflicts:
                print("AUDIT FAILURE",root,es,flush=True)
                raise AssertionError("no opposite full-residual inequalities")
            ct["opposition verified on full bundle differences"] += 1
            if example is None and kinds=={True} and root[0]!=root[1]:
                s,t = conflicts[0]
                example = (root, [(e.i+1,e.cut+1) for e in es],
                           (s+1,t+1), es[s].i+1,
                           [j for j in ident if es[s].won>>j&1],
                           [j for j in ident if es[s].lost>>j&1])
    rr.cache_clear()
    neighbors.cache_clear()

for root in roots:
    audit(root)
print("Distinct 12-item roots:", len(roots))
for k,ct in sorted(counts.items()):
    print("Split", (k,8-k), dict(ct))
print("Full-report cancellation example (not a counterexample):"
      " root, one-based moves, opposed steps, mover, won then lost, lost then won:", example)
```
