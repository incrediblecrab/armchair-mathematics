```python
from pathlib import Path
import runpy

root = Path("marked_t2_kmlee350")
script = root / "semantics.py"
source = r'''
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import audit

ROOT = Path(__file__).resolve().parent
ALL = (1 << 16) - 1
A, B, L, Z = [sum(1 << v for v in range(16) if v & (1 << i)) for i in range(4)]

class Traced(audit.Formula):
    def __init__(self):
        super().__init__()
        self.blocks = []
    def bound(self, guard, k, ls):
        start, first = len(self.cl), self.nv
        super().bound(guard, k, ls)
        self.blocks.append((start, len(self.cl), first, self.nv, guard, k, tuple(ls)))

def clause(*ls):
    elems = frozenset(ls)
    if 1 in elems or any(-l in elems for l in elems):
        return None
    return tuple(sorted(elems - {-1}))

def check_counter(cs, block):
    start, stop, first, last, guard, k, inputs = block
    need = k - sum(l == 1 for l in inputs)
    live = tuple(l for l in inputs if abs(l) != 1)
    assert len({abs(l) for l in live}) == len(live)
    if need <= 0 or need > len(live):
        tail = [] if need <= 0 else [clause(-guard)]
        assert cs[start:stop] == [c for c in tail if c is not None] and first == last
        return 0
    # The short counter counts failures if fewer failures than successes
    # suffice to decide the threshold. Demand its dependencies backwards.
    failures = len(live) - need + 1
    inverted = failures < need
    if inverted:
        live = tuple(-l for l in live)
    target = min(need, failures)
    N = len(live)
    levels = {N: {target}}
    for i in range(N, 1, -1):
        levels[i-1] = {q for j in levels[i] for q in (j-1, j) if 1 <= q < i}
    assert levels[1] == {1}
    prev = {1: live[0]}
    pos, z = start, first
    for i in range(2, N+1):
        cur = {}
        for j in sorted(levels[i]):
            z += 1
            cur[j] = z
            a = -1 if j == i else prev[j]
            b = 1 if j == 1 else prev[j-1]
            l = live[i-1]
            # Test the ACTUAL serialized gate clauses on all 16 valuations
            # of its signed inputs and output, not against a clause template.
            truth = {1: ALL, -1: 0}
            for w, mask in ((a,A),(b,B),(l,L),(z,Z)):
                if abs(w) != 1:
                    assert w not in truth
                    truth[w], truth[-w] = mask, ALL ^ mask
            wanted = ALL ^ (Z ^ (truth[a] | (truth[b] & truth[l])))
            actual = ALL
            while pos < stop-1 and cs[pos] and max(map(abs, cs[pos])) == z:
                m = 0
                for w in cs[pos]:
                    m |= truth[w]
                actual &= m
                pos += 1
            assert actual == wanted, ("threshold recurrence",i,j,z)
        prev = cur
    assert z == last
    final = -prev[target] if inverted else prev[target]
    assert cs[pos:stop] == [clause(-guard, final)]
    return last-first

stats = Counter()
def inspect(K,g,X,marks):
    s,d,bit,*counts = K
    V = range(s+d+3)
    P = tuple(combinations(V,2))
    assert set(X) == set(P)
    cols = list(V)[d+1:]
    left,right = cols[:2]
    J = {(left,right)} if bit else set()
    for col,mask in zip(cols[2:], (i for i,c in enumerate(counts) for _ in range(c)), strict=True):
        if mask & 1: J.add((left,col))
        if mask & 2: J.add((right,col))
    # Root-row witnesses can use only columns. Columns in every independent
    # s-set are forced nonneighbors in F of every row; no other masks fixed.
    I = [set(C) for C in combinations(cols,s) if J.isdisjoint(combinations(C,2))
         and all(not (u in C and v in C) for u,v in J)]
    assert I
    compulsory = set.intersection(*I)
    ids = {1}
    def fresh(v):
        assert v > 1 and v not in ids
        ids.add(v)
    for (u,v),x in X.items():
        fixed = ((1 if v <= d else -1) if u == 0 else
                 (1 if (u,v) in J else -1) if u in cols else
                 -1 if v in compulsory else None)
        if fixed is None:
            fresh(x)
        else:
            assert x == fixed
    expected = Counter()
    def expect(guard, k, ls):
        expected[guard,k,tuple(sorted(ls))] += 1
    for v in V:
        incident = [X[e] for e in P if v in e]
        expect(1,1,incident)
        expect(1,len(V)-1-d,(-x for x in incident))
    expect(1,1+(d+1)*(d+2)//2,X.values())

    assert set(marks) == {e for e in P if X[e] != -1}
    base = set()
    for e,W in marks.items():
        eligible = {v for v in V if v not in e and
                    all(X[tuple(sorted((v,u)))] != 1 for u in e)}
        assert set(W) == eligible
        for z in W.values():
            fresh(z)
        expect(X[e],s,W.values())
        on = {v: 1 if v in e else W.get(v,-1) for v in V}
        for u,v in P:
            if (u,v) != e:
                c = clause(-on[u],-on[v],-X[u,v])
                if c is not None:
                    base.add(c)
    assert Counter((guard,k,tuple(sorted(ls))) for _,_,_,_,guard,k,ls in g.blocks) == expected

    # Read clauses from the same DIMACS bytes that name the proof, and
    # exhaust them: constant, graph/witness restrictions, or audited counter.
    blob = audit.dimacs(g)
    assert sha256(blob).hexdigest() == digests[K]
    cs = list(map(tuple,audit.read_cnf(blob)))
    assert cs[0] == (1,)
    outside, prev = set(), 1
    for block in g.blocks:
        start, stop, first, last = block[:4]
        assert prev <= start <= stop
        outside.update(cs[prev:start])
        prev = stop
        for v in range(first+1,last+1):
            fresh(v)
        stats["threshold gates"] += check_counter(cs,block)
    outside.update(cs[prev:])
    assert outside == base
    assert ids == set(range(1,g.nv+1))
    stats.update({"shards":1,"marked edges":len(marks),"mark variables":sum(map(len,marks.values())),
                  "counter calls":len(g.blocks),"DIMACS clauses":len(cs)})

if __name__ == "__main__":
    audit.Formula, audit.reference = Traced, inspect
    rows = [json.loads(l) for l in (ROOT/"manifest.jsonl").read_text().splitlines()]
    digests = {tuple(r["key"]):r["cnf"] for r in rows}
    keys = list(audit.shards())
    assert len(digests) == len(keys) == 459 and set(keys) == set(digests)
    for K in keys:
        audit.build(K)
    print("Clause/exhaustive local gate audit:", dict(stats))
'''
# Independence of an s-set is a literal unordered-edge test.
source = source.replace("if J.isdisjoint(combinations(C,2))\n         and all", "if all")
script.write_text(source)
import sys
sys.path.insert(0,str(root.resolve()))
runpy.run_path(str(script),run_name="__main__")
```
