```python
import itertools as it
import math
from collections import Counter
import numpy as np

E = (1, 2, 4, 8, 16)
F = tuple(x for x in range(1, 31) if x not in E)
bit = {x: 1 << i for i, x in enumerate(F)}
FULL = (1 << 32) - 1
GL = 31 * 30 * 28 * 24 * 16

def independent(seq):
    piv = [0] * 5
    for x in seq:
        while x and piv[x.bit_length()-1]:
            x ^= piv[x.bit_length()-1]
        if not x:
            return False
        piv[x.bit_length()-1] = x
    return True

# Every spanning set can be normalized to contain E. It was covered
# in turn 1 iff it contains some GL-image of the six-element circuit.
# In the remaining normalized sets 31 must be absent.
bad = np.zeros(1 << len(F), dtype=bool)
ncircuits = 0
for a, b, c, d, e in it.combinations(range(1, 32), 5):
    f = a ^ b ^ c ^ d ^ e
    if f > e and independent((a, b, c, d, e)):
        ncircuits += 1
        if f != 31:
            bad[sum(bit.get(x, 0) for x in (a,b,c,d,e,f))] = True
assert ncircuits == GL // math.factorial(6)
for i in range(len(F)):
    h = bad.reshape(-1, 2, 1 << i)
    h[:, 1, :] |= h[:, 0, :]
del h
L = np.flatnonzero(~bad).astype(np.uint32)
del bad
print("six-circuits; remaining basis-normalized sets:", ncircuits, len(L), flush=True)

# Identify exactly the GL-orbits on these normalized sets. A basis
# exchange replaces e_j by v with bit j set, then normalizes again.
# The basis-exchange graph is connected; coordinate swaps supply all
# possible orderings of the final basis.
ids = np.arange(len(L), dtype=np.int32)
root = ids.copy()

def join_map(f, src):
    global root
    if not len(src):
        return
    z = L[src]
    assert 31 not in [f(x) for x in E]
    assert not np.any(z & sum(bit[x] for x in F if f(x) == 31))
    out = np.full(len(src), sum(bit.get(f(x), 0) for x in E), dtype=np.uint32)
    for start in range(0, len(F), 8):
        chunk = F[start:start+8]
        tab = np.zeros(1 << len(chunk), dtype=np.uint32)
        for j, x in enumerate(chunk):
            n = 1 << j
            tab[n:2*n] = tab[:n] | np.uint32(bit.get(f(x), 0))
        out |= tab[(z >> start) & (len(tab)-1)]
    dst = np.searchsorted(L, out)
    assert np.all(dst < len(L)) and np.array_equal(L[dst], out)
    keep = src < dst  # every generator used here is an involution
    s, t = src[keep], dst[keep]
    while len(s):
        a, b = root[s], root[t]
        different = a != b
        if not np.any(different):
            break
        s, t, a, b = s[different], t[different], a[different], b[different]
        np.minimum.at(root, np.maximum(a,b), np.minimum(a,b))
        while True:
            new = root[root]
            if np.array_equal(new, root):
                break
            root = new

for j in range(4):
    p, q = 1 << j, 2 << j
    join_map(lambda x: x ^ (p|q) if bool(x&p) != bool(x&q) else x, ids)
for v in F:
    src = ids[(L & bit[v]) != 0]
    for e in E:
        if v & e:
            join_map(lambda x: x ^ (v^e) if x&e else x, src)

reps, mult = np.unique(root, return_counts=True)
print("remaining full-rank GL-classes:", len(reps), flush=True)
planes = [(a,b) for a in range(1,32) for b in range(a+1,32) if b < (a^b)]
assert len(planes) == 155

def ones(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def path6(B):
    def dfs(p, free):
        last = p[-1]
        cand = B[last] & free & ~(1 << last)
        if len(p) == 5:
            return p + (next(ones(cand)),) if cand else None
        for y in ones(cand):
            ans = dfs(p+(y,), free & ~B[last])
            if ans is not None:
                return ans
        return None
    return dfs((0,), FULL)

X = np.arange(32)
trip = tuple(np.array(list(it.combinations_with_replacement(range(32),3))).T)
def game(steps):
    safe = ~np.isin(X, steps)
    W = safe[:,None,None] & safe[None,:,None] & safe[None,None,:]
    trail = [int(W[trip].sum())]
    idx = [X^s for s in steps if s]
    while W.any():
        reply = W.copy()
        for p in idx:
            reply |= W[np.ix_(p,p,p)]
        for axis in range(3):
            new = reply.copy()
            for p in idx:
                new &= np.take(reply, p, axis=axis)
            reply = new
        new = W & reply
        if np.array_equal(new,W):
            break
        W = new
        trail.append(int(W[trip].sum()))
    covered = np.zeros_like(W)
    if W.any():
        for r in X:
            p = X^r
            covered |= W[np.ix_(p,p,p)]
    return trail, int(covered[trip].sum())

hist = Counter()
games = Counter()
example = None
mass = 0
for ix, multiplicity in zip(reps, mult):
    z = int(L[ix])
    S = sorted((*E, *(x for x in F if z & bit[x])))
    # Double counting ordered bases converts normalized multiplicity to
    # labeled orbit size, and independently tests the orbit partition.
    bases = sum(independent(b) for b in it.combinations(S, 5))
    labeled, rem = divmod(int(multiplicity) * GL, 120 * bases)
    assert rem == 0 and GL % labeled == 0
    mass += labeled
    steps = [0] + S
    B = [sum(1 << (x^s) for s in steps) for x in X.tolist()]
    dom = any((B[0] | B[a] | B[b]) == FULL for a,b in planes)
    free = path6(B) is None
    hist[len(S), dom, free] += 1
    if free and not dom:
        trail, cov = game(steps)
        games[len(trail)-1, trail[-1], cov] += 1
        if example is None or len(trail) > len(example[1]):
            example = (S, trail, cov)
        if cov == math.comb(34,3):
            print("HIT: S, induced-P6 count, state counts, covered openings:",
                  S, 0, trail, cov, flush=True)

print("labeled full-rank sets containing no six-circuit:", mass)
print("degree: (GL classes, P6-free, no dominating triple, both)")
for d in sorted({k[0] for k in hist}):
    h = {(b,f): hist[d,b,f] for b,f in it.product((False,True),repeat=2)}
    print(d, (sum(h.values()), h[0,1]+h[1,1], h[0,0]+h[0,1], h[0,1]))
print("remaining games (strict rounds, fixed states, covered openings):", dict(games))
print("one longest trail (S, states, covered openings):", example)
```
