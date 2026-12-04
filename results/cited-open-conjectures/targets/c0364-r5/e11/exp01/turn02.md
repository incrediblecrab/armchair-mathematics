```python
import gzip, json, os
from collections import Counter
from functools import lru_cache

path = "/home/runner/work/_temp/w/ktt_slice_8iuuzer_/catalog.json.gz"
with gzip.open(path, "rt") as f:
    atoms, E, catalog = json.load(f)
n = len(atoms)
full = (1 << n) - 1
out = [sum(1 << j for j, a in enumerate(row) if a) for row in E]
inc = [sum(1 << j for j in range(n) if E[j][i]) for i in range(n)]
assert not any(E[i][i] for i in range(n))

def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def union(rows, mask):
    r = 0
    for i in vertices(mask):
        r |= rows[i]
    return r

def ears(S):
    # Minimal directed paths leaving and returning to S. Disallow
    # forward shortcuts, which would give a proper sub-ear.
    start = union(out, S) & ~S
    end = union(inc, S) & ~S
    def walk(v, used, forbidden):
        if (1 << v) & end:
            yield used
            return
        choices = out[v] & ~forbidden
        for w in vertices(choices):
            yield from walk(w, used | (1 << w), forbidden | out[v])
    for v in vertices(start):
        yield from walk(v, 1 << v, S | start)

@lru_cache(None)
def rank(S):
    # Quotient dimension at multiplicities all one, for strong S:
    # number of arrows minus number of vertices plus one.
    ids = list(vertices(S))
    return 1 - len(ids) + sum(E[i][j] for i in ids for j in ids)

cycles = set()
for i in range(n):
    for P in ears(1 << i):
        S = P | (1 << i)
        if all((out[j] & S).bit_count() == 1 for j in vertices(S)):
            cycles.add(S)

# Every strong support contains a chordless cycle. Within a larger
# strong support, every proper strong subset admits a minimal ear.
# Stop at the first support of quotient dimension >=3, since adding
# more atoms cannot lower either the LR coefficient or the dimension.
low = {S for S in cycles if rank(S) <= 2}
high = cycles - low
todo = list(low)
while todo:
    S = todo.pop()
    for P in ears(S):
        H = S | P
        if rank(H) >= 3:
            high.add(H)
        elif H not in low:
            low.add(H)
            todo.append(H)

print("Atoms, distinct directed edges, arrow multiplicities:",
      n, sum(x.bit_count() for x in out), sorted(Counter(a for row in E for a in row if a).items()))
print("Chordless cycle (size, quotient dimension) histogram:",
      sorted(Counter((s.bit_count(), rank(s)) for s in cycles).items()))
print("Strong low-dimensional supports (size, dimension):",
      sorted(Counter((s.bit_count(), rank(s)) for s in low).items()))
print("High-dimensional frontier before dominance pruning:", len(high))

# Keep only inclusion-minimal frontier supports. A mask of size k
# cannot be minimal if it contains a previously retained smaller mask.
minimal = []
buckets = [[] for _ in range(n)]
for S in sorted(high, key=lambda x: (x.bit_count(), x)):
    if any((S & H) == H for i in vertices(S) for H in buckets[i]):
        continue
    minimal.append(S)
    choices = list(vertices(S))
    i = min(choices, key=lambda j: len(buckets[j]))
    buckets[i].append(S)
print("Minimal high-dimensional supports (size, dimension):",
      sorted(Counter((s.bit_count(), rank(s)) for s in minimal).items()))

# A strong quiver of cycle rank two consists of two cycles sharing a
# directed path (possibly one vertex). If any common vertex has
# multiplicity one, every cycle trace factors into the two primitive
# return traces there. Otherwise its multiplicities dominate the sum
# of the two cycles. Add that single dimension-raising test per support.
doubled = []
for S in low:
    if rank(S) != 2:
        continue
    ids = list(vertices(S))
    forks = [i for i in ids if sum(E[i][j] for j in ids) == 2]
    joins = [j for j in ids if sum(E[i][j] for i in ids) == 2]
    assert len(forks) == len(joins) == 1
    v = joins[0]
    shared = 1 << v
    while v != forks[0]:
        w, = vertices(out[v] & S)
        assert not shared & (1 << w)
        v = w
        shared |= 1 << v
    doubled.append((S, shared))

def boundary(S):
    return sum(atoms[i] for i in vertices(S))

tests = {}
for S, D in [(s, 0) for s in minimal] + doubled:
    k = boundary(S) + boundary(D)
    tests.setdefault(k, (S, D))
assert all(sum((k >> (7*i)) & 127 for i in range(10)) ==
           sum((k >> (7*i)) & 127 for i in range(10,15)) for k in tests)
known = {k:c for layer in catalog for k,c,_ in layer if k in tests}
print("Rank-two shared-path tests:", len(doubled))
print("Distinct boundary tests:",len(tests),"already counted:",len(known),
      "known coefficient histogram:",sorted(Counter(known.values()).items()))
print("Test output-size histogram:",
      sorted(Counter(sum((k >> (7*i)) & 127 for i in range(10,15)) for k in tests).items()))
print("Known candidates c<=3:", [(k, tests[k], c) for k,c in known.items() if c <= 3][:10])
dest = os.path.join(os.path.dirname(path), "frontier.json.gz")
with gzip.open(dest, "wt", compresslevel=3) as f:
    json.dump([[k,S,D,known.get(k,0)] for k,(S,D) in sorted(tests.items())], f,
              separators=(",",":"))
print("Frontier:", dest)
```
