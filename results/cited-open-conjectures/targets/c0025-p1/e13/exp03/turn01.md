```python
from collections import defaultdict
from fractions import Fraction as F
from math import lcm, prod

N = 9
dims = range(1, N + 1)
torus = {d: 2**d - (-1)**d for d in dims}
M = lcm(*torus.values(), *(3 * (d // (d & -d)) for d in dims))
cutoff = F(89, 325)

# Exponent e denotes the root of unity zeta_M^e. A unitary eigenvalue
# orbit is an orbit under e -> -2e; its representative is its least exponent.
root_rep, orbit = {}, {}
for t in torus.values():
    for j in range(t):
        e = j * (M // t)
        if e in root_rep:
            continue
        O = [e]
        x = (-2 * e) % M
        while x != e:
            O.append(x)
            x = (-2 * x) % M
        r = min(O)
        orbit[r] = tuple(O)
        root_rep.update((x, r) for x in O)

def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest

def local_centralizer(f, blocks):
    Q = 2**f
    colsq = sum(min(a, b) for a in blocks for b in blocks)
    indices = [i for b in set(blocks) for i in range(1, blocks.count(b) + 1)]
    return Q**(colsq - sum(indices)) * prod(Q**i - (-1)**(f*i) for i in indices)

# Enumerate the ambient unitary classes independently for a mass check
# and for a direct sum over the missing determinant-one classes.
ambient = [{(): 1}] + [{} for _ in dims]
det_exp = {r: sum(O) % M for r, O in orbit.items()}
for r, O in sorted(orbit.items()):
    f = len(O)
    for n in range(N - f, -1, -1):
        for size in range(1, (N - n) // f + 1):
            for blocks in partitions(size):
                c = local_centralizer(f, blocks)
                for typ, old_c in ambient[n].items():
                    ambient[n + size*f][typ + ((r, blocks),)] = old_c*c

# X^d - omega^k has h distinct roots, each in a single block of size b,
# where d = b*h and b is the 2-part. Every cycle label is realizable.
cycle = {}
for d in dims:
    b = d & -d
    h = d // b
    for k in range(3):
        s = (k * pow(b, -1, 3)) % 3
        roots = [(s + 3*j) * (M // (3*h)) for j in range(h)]
        assert all((d*x - k*(M//3)) % M == 0 for x in roots)
        reps = sorted({root_rep[x] for x in roots})
        assert sum(len(orbit[r]) for r in reps) == h
        cycle[d, k] = [(r, b) for r in reps]

labels = sorted(cycle)
def labelled(n, start=0, det=0):
    if n == 0:
        if det == 0:
            yield ()
        return
    for i in range(start, len(labels)):
        d, k = labels[i]
        if d > n:
            break
        for tail in labelled(n - d, i, (det + k) % 3):
            yield ((d, k),) + tail

print("n | det-one labelled multisets | covered/all det-one GU classes | 3S | delta | delta-89/325")
for n in range(5, N + 1):
    fixed = {}
    count = 0
    for word in labelled(n):
        count += 1
        blocks = defaultdict(list)
        for label in word:
            for r, b in cycle[label]:
                blocks[r].append(b)
        typ = tuple(sorted((r, tuple(sorted(bs))) for r, bs in blocks.items()))
        fixed.setdefault(typ, word)

    su = {typ: c for typ, c in ambient[n].items()
          if sum(det_exp[r]*sum(bs) for r, bs in typ) % M == 0}
    assert fixed.keys() <= su.keys()
    assert sum(F(1, c) for c in ambient[n].values()) == 1
    assert sum(F(1, c) for c in su.values()) == F(1, 3)
    covered = sum(F(3, su[t]) for t in fixed)
    delta = sum(F(3, c) for t, c in su.items() if t not in fixed)
    assert covered + delta == 1
    print(n, count, f"{len(fixed)}/{len(su)}", covered, delta, delta-cutoff, sep=" | ")
    if delta < cutoff:
        for t, word in sorted(fixed.items()):
            print("witness", word, "orbit representatives and blocks",
                  [(str(F(r, M)), bs) for r, bs in t], "GU centralizer", su[t])
```
