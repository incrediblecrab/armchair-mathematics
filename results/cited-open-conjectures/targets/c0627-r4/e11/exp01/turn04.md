```python
from collections import Counter, deque
from itertools import combinations
from math import comb
import numpy as np

V = range(81)
digits = np.array([[x // 3**j % 3 for j in range(4)] for x in V], dtype=np.int16)
powers = np.array([1, 3, 9, 27], dtype=np.int16)
add = (((digits[:, None, :] + digits[None, :, :]) % 3) @ powers).tolist()
neg = (((-digits) % 3) @ powers).tolist()
third = [[neg[add[x][y]] for y in V] for x in V]
ID = bytes(range(256))

def perm(fn):
    return bytes(sum((int(t) % 3) * 3**j for j, t in enumerate(fn(*v)))
                 for v in digits) + ID[81:]

def mul(p, q):
    return p if q is ID else q if p is ID else p.translate(q)

def inv(p):
    return ID if p is ID else bytes.maketrans(p, ID)

def reduce_gens(gs):
    gs = sorted(set(gs) - {ID})
    if len(gs) <= 14:
        return gs
    from sympy.combinatorics import Permutation, PermutationGroup
    out, ps, group = [], [], None
    for g in gs:
        p = Permutation(list(g[:81]))
        if group is None or not group.contains(p):
            out.append(g)
            ps.append(p)
            group = PermutationGroup(ps)
    return out

stabs = [[perm(fn) for fn in (
    lambda a,b,c,d:(a+1,b,c,d), lambda a,b,c,d:(b,c,d,a),
    lambda a,b,c,d:(b,a,c,d), lambda a,b,c,d:(-a,b,c,d),
    lambda a,b,c,d:(a+b,b,c,d))]]
atlas, levels = [[()]], []
while atlas[-1]:
    parents = atlas[-1]
    rows, flags = [], []
    for i, C in enumerate(parents):
        blocked = set(C) | {third[a][b] for a,b in combinations(C, 2)}
        row = [None] * 81
        for x in V:
            if x in blocked or row[x] is not None:
                continue
            f = len(flags)
            flags.append((i, x))
            row[x] = (f, ID)
            todo = deque([(x, ID)])
            while todo:
                z, p = todo.popleft()
                for g in stabs[i]:
                    w = g[z]
                    if row[w] is None:
                        h = mul(p, g)
                        row[w] = (f, inv(h))
                        todo.append((w, h))
        assert all((row[x] is None) == (x in blocked) for x in V)
        rows.append(row)
    fused = [None] * len(flags)
    children, newstabs = [], []
    for f, (i, x) in enumerate(flags):
        if fused[f] is not None:
            continue
        C = tuple(sorted(parents[i] + (x,)))
        k = len(children)
        children.append(C)
        fused[f] = (k, ID)
        autos = set()
        for z, ent in enumerate(rows[i]):
            if ent is not None and ent[0] == f:
                for g in stabs[i]:
                    autos.add(mul(mul(inv(ent[1]), g), rows[i][g[z]][1]))
        for y in C:
            p, j, depth = ID, 0, 0
            for z in C:
                if z != y:
                    j, h = levels[depth][j][p[z]]
                    p = mul(p, h)
                    depth += 1
            other, h = rows[j][p[y]]
            t = mul(p, h)
            if other == f:
                autos.add(t)
            if fused[other] is None:
                fused[other] = (k, inv(t))
            else:
                assert fused[other][0] == k
        newstabs.append(reduce_gens(autos))
    for C, row in zip(parents, rows):
        for x, ent in enumerate(row):
            if ent is not None:
                j, h = fused[ent[0]]
                t = mul(ent[1], h)
                assert tuple(sorted(t[z] for z in C + (x,))) == children[j]
                row[x] = (j, t)
    levels.append(rows)
    atlas.append(children)
    stabs = newstabs
del levels, rows, stabs
print("cap census:", [len(c) for c in atlas], flush=True)

# For 15,16,17 reserve residues choose 15 including 12 doubles.
# For 18,19,20 reserve residues choose 18 including 9 doubles.
def packing(n, d):
    six = np.array(list(combinations(range(n), 6)), dtype=np.int16)
    masks = (1 << six.astype(np.int32)).sum(axis=1, dtype=np.int32)
    marked = np.fromiter((sum(1 << x for x in D) for D in combinations(range(n), d)),
                         dtype=np.int32, count=comb(n, d))
    tested = failed = 0
    first = None
    for C in atlas[n]:
        A = masks[np.all(digits[list(C)][six].sum(axis=1) % 3 == 0, axis=1)]
        feasible = np.zeros(1 << n, dtype=np.bool_)
        j,k = np.triu_indices(len(A))
        overlap, union = A[j] & A[k], A[j] | A[k]
        for i,a in enumerate(A):
            offset = j.searchsorted(i)
            b,c = overlap[offset:], union[offset:]
            ok = (a & b) == 0
            feasible[(b | (a & c))[ok]] = True
        for bit in range(n):
            halves = feasible.reshape(-1, 2, 1 << bit)
            halves[:,1,:] |= halves[:,0,:]
        bad = marked[~feasible[marked]]
        tested += len(marked)
        failed += len(bad)
        if len(bad) and first is None:
            first = (C, tuple(C[i] for i in range(n) if int(bad[0]) >> i & 1))
    print("reserve support / doubles / marked cases / no three sixes / first failure:",
          n, d, tested, failed, first, flush=True)
    return not failed

pack15 = packing(15, 12)
pack18 = packing(18, 9)

# Recheck the two needed W=13 lists, and independently check W=14 so the
# non-triple-free branch need not rely on the supplied W=14 research log.
FULL = (1 << 81) - 1
repeat = sum(1 << (81*j) for j in range(15))
ops = []
for v in digits.tolist():
    op = []
    for j,t in enumerate(v):
        if t:
            s = 3**j
            left = sum(1 << x for x in V if x // s % 3 + t < 3)
            op.append((left*repeat, t*s, (FULL ^ left)*repeat, (3-t)*s))
    ops.append(tuple(op))

def shift(bits, x):
    for lo,a,hi,b in ops[x]:
        bits = ((bits & lo) << a) | ((bits & hi) >> b)
    return bits

def push(dp, x):
    return dp | (shift(dp, x) << 81)

def masslists(reserve):
    out = set()
    def visit(r, L):
        if r < 11:
            out.add(tuple(sorted(L)))
        else:
            for u in (1,2,3):
                visit(r-3*u, L+(u,))
    visit(reserve, ())
    return sorted(out)

def subset_masses(L):
    masses = {0}
    for u in L:
        masses |= {m+u for m in masses}
    return sorted(masses - {0})

def possible(L, H):
    L = sorted(L, key=lambda u:(H[u].bit_count(), u))
    masses = [0]
    bydepth = []
    for u in L:
        bydepth.append(tuple(m+u for m in masses))
        masses += [m+u for m in masses]
    cache = {}
    def go(t, sums, previous):
        dom = FULL
        for m,s in zip(bydepth[t], sums):
            if s:
                key = (m,s)
                v = cache.get(key)
                if v is None:
                    v = cache[key] = shift(H[m], neg[s])
                dom &= v
            else:
                dom &= H[m]
            if not dom:
                return False
        if t and L[t] == L[t-1]:
            dom &= ~((1 << previous)-1)
        if t+1 == len(L):
            return bool(dom)
        while dom:
            bit = dom & -dom
            dom ^= bit
            y = bit.bit_length()-1
            if go(t+1, sums+[add[s][y] for s in sums], y):
                return True
        return False
    return go(0, [0], 0)

def token_filter(W, lists):
    stats = Counter()
    perlist = [Counter() for L in lists]
    masses = [subset_masses(L) for L in lists]
    for n in range((W+1)//2, W+1):
        for C in atlas[n]:
            base = 1
            for x in C:
                base = push(base, x)
            for D in combinations(C, W-n):
                stats["profiles"] += 1
                dp = base
                for x in D:
                    dp = push(dp, x)
                if (dp >> (81*12)) & 1:
                    continue
                assert not ((dp >> (81*3)) & 1)
                stats["misses"] += 1
                layers = [(dp >> (81*j)) & FULL for j in range(13)]
                H = [FULL ^ (layers[12-m] | (layers[3-m] if m <= 3 else 0))
                     for m in range(1+max(map(sum, lists)))]
                for i,L in enumerate(lists):
                    if any(not H[m] for m in masses[i]):
                        result = "full"
                    else:
                        result = "sat" if possible(L,H) else "unsat"
                    perlist[i][result] += 1
                    stats[result] += 1
    print("W / list count / census:", W, len(lists), dict(stats), flush=True)
    if W == 13:
        print("W=13 breakdown:", [(L,dict(z)) for L,z in zip(lists,perlist)], flush=True)
    return stats["sat"] == 0

t13 = token_filter(13, [(2,2,2,2), (2,2,2,3)])
lists14 = masslists(26)
assert len(lists14) == 19
t14 = token_filter(14, lists14)
maxcap = len(atlas)-2
print("All 29-term triple-free reserves covered:",
      maxcap == 20 and pack15 and pack18)
print("Thirteen-disjoint-triples hypothesis computationally established:",
      maxcap == 20 and pack15 and pack18 and t13 and t14)
```
