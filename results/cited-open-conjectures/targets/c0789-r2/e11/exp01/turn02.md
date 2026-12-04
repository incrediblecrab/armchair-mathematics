```python
from itertools import combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

J = tuple(range(1, 8))
shapes = [h for h in combinations_with_replacement(range(7), 7)
          if sum(h) == 14 and dot(h, h) == 40]
rows = sorted({p for h in shapes for p in permutations(h)})
par = lambda h: tuple(x % 2 for x in h)
supports = [tuple((r & j).bit_count() % 2 for j in J) for r in J]
groups = [[h for h in rows if par(h) == s] for s in supports]

def bits(flags):
    return int.from_bytes(np.packbits(flags, bitorder='little').tobytes(), 'little')

def tables(groups, target):
    v = [np.asarray(g, dtype=np.int16) for g in groups]
    return {(i,j): [bits(x) for x in (v[i] @ v[j].T == target)]
            for i in range(7) for j in range(i+1, 7)}

def complete(groups, target, gauge=False):
    adj = tables(groups, target)
    nz = [[sum(1 << j for j,x in enumerate(a) if x) for a in g] for g in groups]
    @lru_cache(None)
    def canonical(i, seen):
        out = 0
        for t,a in enumerate(groups[i]):
            old = nz[i][t] & seen
            # Column signs: a column's first nonzero must be positive.
            # Row sign: its first previously seen nonzero must be positive.
            if old and a[(old & -old).bit_length()-1] < 0:
                continue
            if all(x >= 0 or seen & (1 << j) for j,x in enumerate(a)):
                out |= 1 << t
        return out
    def visit(i, chosen, dom, seen):
        if i == 7:
            yield chosen
            return
        opts = dom[0]
        if gauge:
            opts &= canonical(i, seen)
        while opts:
            b = opts & -opts
            opts ^= b
            t = b.bit_length()-1
            rest = [dom[j-i] & adj[i,j][t] for j in range(i+1,7)]
            if all(rest):
                yield from visit(i+1, chosen+(groups[i][t],), rest, seen | nz[i][t])
    yield from visit(0, (), [(1 << len(g))-1 for g in groups], 0)

allH = set(complete(groups, 26))
assert len(allH) == 512
S = set(supports)
autos = [p for p in permutations(range(7))
         if {tuple(s[j] for j in p) for s in supports} == S]
assert len(autos) == 168
def transform(H, p):
    g = [tuple(h[j] for j in p) for h in H]
    return tuple(sorted(g, key=lambda h: supports.index(par(h))))
@lru_cache(None)
def arows(h):
    return tuple(a for a in product(*(range(-x,x+1,2) for x in h)) if dot(a,a)==16)

# Give one fully distance-labelled profile if the congruence can be met.
def label(H, A):
    signs = np.array([(1,)+ss for ss in product((1,-1), repeat=6)], dtype=np.int16)
    a = np.array(A, dtype=np.int16)
    for p in permutations(J):
        residues = (-(signs * p) @ a.T) % 15
        magnitudes = np.minimum(residues, 15-residues)
        k = np.flatnonzero(np.all(np.sort(magnitudes, axis=1) == J, axis=1))
        if len(k):
            k = int(k[0])
            c = np.argsort(p)
            r = np.argsort(magnitudes[k])
            h = np.asarray(H)[r][:,c]
            a = (a * signs[k] * np.where(residues[k] <= 7,1,-1)[:,None])[r][:,c]
            assert np.array_equal((-a @ np.array(J)) % 15, J)
            assert np.array_equal(h @ h.T, 14*np.eye(7,dtype=int)+26)
            assert np.array_equal(a @ a.T, 16*np.eye(7,dtype=int))
            return h.tolist(), a.tolist()

remaining = set(allH)
example = None
out = []
while remaining:
    H = min(remaining)
    orb = {transform(H,p) for p in autos}
    assert orb <= remaining
    remaining -= orb
    num = 0
    variants = Counter()
    for A in complete([arows(h) for h in H], 0, gauge=True):
        num += 1
        variants[sum(any(abs(x)==3 for x in a) for a in A)] += 1
        if example is None:
            example = label(H,A)
    out.append((len(orb), tuple(sorted(shapes.index(tuple(sorted(h))) for h in H)),
                num, sorted(variants.items())))
print("Per H orbit: orbit size, H row types, sign-normalized A count, histogram by #rows with a 3")
for x in out:
    print(x)
print("One profile (rows d=1..7, columns j=1..7); H,A:", example)
```
