```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
import numpy as np

N = 8192
F = N - 1
def rot(x, k):
    return ((x << k) | (x >> (13-k))) & F

pc = np.array([x.bit_count() for x in range(N)], dtype=np.uint8)
lines = [rot(sum(1 << i for i in (0, 1, 3, 9)), j) for j in range(13)]
assert all((x & y).bit_count() == 1 for i, x in enumerate(lines) for y in lines[:i])
has = np.array([any(x & l == l for l in lines) for x in range(N)])
free = ~has & ~has[::-1]  # neither color contains a line
print("line-free blockers by size:", Counter(int(pc[x]) for x in np.flatnonzero(free)))
assert set(pc[free]) == {6, 7}
six = list(map(int, np.flatnonzero(free & (pc == 6))))
s = np.array(six)
neighbors = [sum(1 << j for j, y in enumerate(six) if not x & y) for x in six]

def unions(x):
    u = np.zeros(N, dtype=np.uint16)
    for i in range(13):
        b = 1 << i
        u[b:2*b] = u[:b] | rot(x, i)
    return u

J = np.arange(N)
powers = np.array([1 << i for i in range(27)], dtype=np.int32)
def weights(a, c, e, ua, uc, uc1):
    j, k = J & (F ^ e), J & e
    even = ua[j] | uc1[k]
    odd = uc[j] | ua[k]
    w = powers[26 - pc[even] - pc[odd]]
    for i in range(13):
        q = w.reshape(-1, 2, 1 << i)
        q[:, 0] -= q[:, 1]
    assert w.min() >= 0 and w.sum() == 1 << 26
    assert w[(J & 1) != 0].sum() == 1 << (26-a.bit_count()-c.bit_count())
    return w

# Select all positive line profiles. Among the others, each 7-mask
# conflicts only with its complementary 6-mask. Start with all 7-masks:
# switching to x of size 6 gains w[x]-w[F^x]. Only 6-vs-6 edges remain.
def optimize(w):
    base = int(w[has].sum() + w[F ^ s].sum())
    g = list(map(int, w[s] - w[F ^ s]))
    active = sum(1 << i for i, z in enumerate(g) if z > 0)

    @lru_cache(None)
    def mw(v):
        if not v:
            return 0
        b = v & -v
        comp = front = b
        while front:
            t = front & -front
            front ^= t
            h = neighbors[t.bit_length()-1] & v & ~comp
            comp |= h
            front |= h
        if comp != v:
            return mw(comp) + mw(v ^ comp)
        deg, pivot, rest = -1, 0, v
        while rest:
            t = rest & -rest
            rest ^= t
            i = t.bit_length()-1
            d = (neighbors[i] & v).bit_count()
            if d > deg:
                deg, pivot = d, i
        if deg == 0:
            return g[pivot]
        t = 1 << pivot
        return max(mw(v ^ t), g[pivot] + mw(v & ~(t | neighbors[pivot])))

    h = mw(active)
    mw.cache_clear()
    return base+h, int(w[has].sum()), sum(z for z in g if z > 0)-h

reps = [a for a in range(N) if a.bit_count() >= 3 and
        a == min(rot(a, k) for k in range(13))]
eps = [e for e in range(N) if e.bit_count() <= 3 and
       e == min(rot(e, k) for k in range(13))]
cs = [1] + [1 | (1 << d) for d in range(1, 7)]
ct = {c: (unions(c), unions(rot(c, 1))) for c in cs}
rows = defaultdict(list)
best = (Fraction(-1), None)

def test(a, c, e, ua):
    global best
    if a == F and c == 1 and not e:
        return
    uc, uc1 = ct[c]
    w = weights(a, c, e, ua, uc, uc1)
    val, line, loss = optimize(w)
    target = 1 << (26-a.bit_count()-c.bit_count())
    r = Fraction(val, target)
    rec = (r, a, c, e, val, target, line, loss)
    rows[(e.bit_count(), c.bit_count())].append(rec)
    if r > best[0]:
        best = r, rec
    if val > target:
        # Recover an optimizer independently for the certificate.
        from pysat.formula import WCNF
        from pysat.examples.rc2 import RC2
        gain = w[s] - w[F ^ s]
        pos = [i for i in range(len(s)) if gain[i] > 0]
        f = WCNF()
        for i in pos:
            f.append([i+1], weight=int(gain[i]))
            for j in pos:
                if j < i and not six[i] & six[j]:
                    f.append([-i-1, -j-1])
        with RC2(f) as solver:
            model = set(solver.compute() or [])
        chosen = set(map(int, np.flatnonzero(has & (w > 0))))
        for i, x in enumerate(six):
            y = x if i in pos and i+1 in model else F ^ x
            if w[y]:
                chosen.add(y)
        assert sum(int(w[x]) for x in chosen) == val
        assert all(x & y for x in chosen for y in chosen)
        print("WIN: A,C,epsilon bitmasks; size,target:", a,c,e,val,target)
        print("positive (profile,weight):", [(x,int(w[x])) for x in sorted(chosen)])
        raise SystemExit

# With epsilon=0 the even and odd ground coordinates can rotate
# independently, so necklaces for A and undirected distances for C suffice.
for a in reps:
    ua = unions(a)
    for c in cs:
        test(a, c, 0, ua)
# For A full, translating B by an even residue normalizes C, independently
# of cyclically relabeling indices to normalize epsilon.
ua = unions(F)
for e in eps[1:]:
    for c in cs:
        test(F, c, e, ua)

print("A necklaces:", len(reps), "epsilon necklaces:", len(eps))
print("group=(number of flips,|C|); best=(ratio,A,C,E,size,target,line-only,conflict loss)")
for key, rr in sorted(rows.items()):
    print(key, "cases", len(rr), "best", max(rr), "ties",
          sum(z[0] == 1 for z in rr), "nonzero conflict loss", sum(z[-1] > 0 for z in rr))
print("overall best:", best[1])
```
