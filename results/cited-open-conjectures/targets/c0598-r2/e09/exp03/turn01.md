```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter

def norm(v):
    u = pow(next(x % 5 for x in v if x % 5), -1, 5)
    return tuple(x * u % 5 for x in v)

V = sorted({norm(v) for v in product(range(5), repeat=3) if any(v)})
assert len(V) == 31
def inc(p, l):
    return sum(x*y for x, y in zip(V[p], V[l])) % 5 == 0

tau = [V.index(norm((-x, y, z))) for x, y, z in V]
fixed = [p for p in range(31) if tau[p] == p]
rep = [p for p in range(31) if p < tau[p]]
assert (len(fixed), len(rep)) == (7, 12)
F = [(p,l) for p in range(31) for l in range(31) if inc(p,l)]
fid = {f:i for i,f in enumerate(F)}
assert len(F) == 186
def flagbit(p,l):
    return 1 << fid[p,l]

roots = [sum(flagbit(p,l) for p,l in zip(fixed,ls))
         for ls in permutations(fixed) if all(inc(p,l) for p,l in zip(fixed,ls))]
assert len(roots) == 6

options = [{} for p in rep]
for i,p in enumerate(rep):
    for j,l in enumerate(rep):
        choices = [q for q in (l,tau[l]) if inc(p,q)]
        assert len(choices) <= 1
        if choices:
            q, = choices
            options[i][j] = flagbit(p,q) | flagbit(tau[p],tau[q])
assert all(len(row) == 5 for row in options)
assert all(sum(j in row for row in options) == 5 for j in range(12))
ALL = (1 << 12) - 1

@lru_cache(None)
def ways(rows, used):
    if not rows:
        return 1
    b = rows & -rows
    return sum(ways(rows ^ b, used | 1<<j) for j in options[b.bit_length()-1]
               if not used & (1<<j))

A = [sum(1<<j for j,(q,m) in enumerate(F)
         if i != j and (inc(p,m) or inc(q,l))) for i,(p,l) in enumerate(F)]
def indices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

@lru_cache(120000)
def witness(S, k):
    def extend(v, free, need):
        if not need:
            return (v,)
        if free.bit_count() < need:
            return None
        candidates = A[v] & free
        later = free & ~A[v]
        for w in indices(candidates):
            tail = extend(w, later, need-1)
            if tail is not None:
                return (v,) + tail
        return None
    for v in indices(S):
        path = extend(v, S ^ (1<<v), k-1)
        if path is not None:
            pts, ls = zip(*(F[w] for w in path))
            assert len(set(pts)) == len(set(ls)) == len(path) == k
            assert all((inc(pts[i],ls[j]) or inc(pts[j],ls[i])) == (j == i+1)
                       for j in range(k) for i in range(j))
            return path
    return None

def connected(S):
    reached = frontier = S & -S
    while frontier:
        nb = 0
        for v in indices(frontier):
            nb |= A[v]
        frontier = nb & S & ~reached
        reached |= frontier
    return reached == S

def first_completion(S, rows, used):
    while rows:
        b = rows & -rows
        rows ^= b
        for j, flags in options[b.bit_length()-1].items():
            bit = 1<<j
            if not used & bit and ways(rows, used|bit):
                used |= bit
                S |= flags
                break
        else:
            raise AssertionError("infeasible prefix")
    return sorted(F[i] for i in indices(S))

print("Point and line IDs: zero-based sorted normalized triples:", V, flush=True)
for partial in (False, True):
    omissions = list(range(12)) if partial else [None]
    for k in (6,7):
        killed = Counter()
        weighted = Counter()
        survivors = Counter()
        sample = []
        first_survivor = []
        def search(S, rows, used, depth):
            n = ways(rows, used)
            if not n:
                return
            path = witness(S,k)
            if path is not None:
                killed[depth] += 1
                weighted[depth] += n
                if not sample:
                    sample.append((first_completion(S, rows, used), [F[v] for v in path]))
                return
            if not rows:
                con = connected(S)
                survivors[con] += 1
                if con and not first_survivor:
                    first_survivor.append(sorted(F[v] for v in indices(S)))
                return
            b = rows & -rows
            for j,flags in options[b.bit_length()-1].items():
                if not used & (1<<j):
                    search(S|flags, rows^b, used|(1<<j), depth+1)
        total = 0
        for skip in omissions:
            rows = ALL if skip is None else ALL ^ (1<<skip)
            total += len(roots)*ways(rows,0)
            for root in roots:
                search(root,rows,0,0)
        assert sum(weighted.values()) + sum(survivors.values()) == total
        print("order", 29 if partial else 31, "k", k, "labeled matchings", total,
              "pruned completable branches", sum(killed.values()),
              "by added orbit count", sorted(killed.items()),
              "labeled completions pruned by depth", sorted(weighted.items()),
              "path-free disconnected", survivors[False],
              "path-free connected for game solver", survivors[True], flush=True)
        if k == 7 and sample:
            print("Example completion (point,line) and its induced path:", sample[0], flush=True)
        if first_survivor:
            print("First connected survivor:", first_survivor[0], flush=True)
```
