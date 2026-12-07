```python
from itertools import permutations
from collections import Counter

E, T, L = 1023, 764, 5
cols = tuple(range(8, 16)) + (1, 2)
def sub(f, g):
    return (f & g) == f

span = [{0}]
for f in range(1, E + 1):
    e = f & -f
    S = span[f ^ e]
    span.append(S | {v ^ cols[e.bit_length() - 1] for v in S})
r = [f.bit_count() - 4 + len(span[E ^ f]).bit_length() - 1 for f in range(E + 1)]
cl = [sum(1 << i for i in range(10) if r[f | (1 << i)] == r[f]) for f in range(E + 1)]
flats = [f for f in range(E + 1) if cl[f] == f]
Ks = [k for k in flats if r[k] == 2 and sub(k, 271) and cl[k | 3] == 271]

# The standard basis vector 4 is not a column; its image need not be a column.
orbit, aut, stab = set(), 0, 0
for images in permutations(range(1, 16), 4):
    phi = [0]
    for v in images:
        phi += [x ^ v for x in phi]
    if len(set(phi)) != 16 or {phi[c] for c in cols} != set(cols):
        continue
    aut += 1
    perm = [1 << cols.index(phi[c]) for c in cols]
    def act(f):
        return sum(p for i, p in enumerate(perm) if f & (1 << i))
    if act(T) == T and act(L) == L:
        stab += 1
        orbit.add(act(15))
assert 15 in orbit and cl[260] in Ks
print("automorphism group order, stabilizer order, orbit, Ks:", aut, stab, sorted(orbit), Ks)

for p, b in [(3, 271), (5, 31)]:
    mids = [g for g in flats if g not in (p,b) and sub(p,g) and sub(g,b)]
    X = [p, *mids, b]
    assert r[b] == r[p]+2 and sum(g^p for g in mids) == b^p
    print("interval endpoints, flats, ranks, blocks:", (p,b), X, [r[f] for f in X], [g^p for g in mids])
    for label, O in [("singleton", {15}), ("orbit", orbit)]:
        for k in Ks:
            rows = [(2*max(0, (f&T).bit_count()-1) + int(f in O),
                     int(sub(k,f)), int(sub(L,f))) for f in X]
            slack = tuple(col[-1] + (len(mids)-1)*col[0] - sum(col[1:-1]) for col in zip(*rows))
            print(label, "K", k, "heights (constant,s,t)", rows, "slack", slack)
            if (p,b) == (5,31):
                assert slack[0] < 0 and slack[1:] == (0,0)
                print("nef projection empty for every rational (s,t), before V and Q constraints")
```
