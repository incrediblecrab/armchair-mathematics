```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import xor
from sympy import Matrix

p = 11
row = (1 << p) - 1
full = (1 << (p*p)) - 1
low = [sum(((1 << (p-b)) - 1) << (p*y) for y in range(p)) for b in range(p)]

def points(mask):
    while mask:
        bit = mask & -mask
        y, x = divmod(bit.bit_length()-1, p)
        yield x, y
        mask ^= bit

lines = {
    (a,b): sum(1 << (p*y+x) for x in range(p) for y in range(p)
               if (a*x + b*y) % p == 1)
    for a in range(p) for b in range(p) if a or b
}

@lru_cache(None)
def line_count(H):
    return sum((H & ~L) == 0 for L in lines.values()) if H else 0

@lru_cache(None)
def holes(e, xs):
    # Bit 11*y+x represents (x,y). Start with the subset sums of e copies of (1,0).
    S = (1 << (e+1))-1
    for b in xs:
        T = ((S & low[b]) << b) | ((S & (full ^ low[b])) >> (p-b))
        S |= ((T << p) & full) | (T >> (p*(p-1)))
    return full ^ S

hist = Counter()
examples = {}
def record(e, xs, weight, atom):
    H = holes(e, xs)
    nlines = line_count(H)
    if H and not nlines:
        print("EXCEPTION: atom=(1,0)^10 times (x,1) for x in", atom)
        print("R=(1,0)^%d times (x,1) for x in" % e, xs, "holes", list(points(H)))
        raise SystemExit
    key = (10-e, H.bit_count(), nlines)
    hist[key] += weight
    examples.setdefault(key, (e, xs, H))

atoms = 0
quotient_atoms = []
for X in combinations_with_replacement(range(p), p):
    s = sum(X) % p
    if s == 0:
        # A length-11 zero-sum sequence in C11 is minimal iff its first 10
        # terms are zero-sum-free: use complementation for a sum using the last.
        S = 1
        for b in X[:-1]:
            T = ((S << b) & row) | (S >> (p-b))
            if T & 1:
                break
            S |= T
        else:
            quotient_atoms.append(X)
    if s != 1:
        continue
    atoms += 1
    record(8, X, comb(10,2), X)
    for i in range(11):
        Y = X[:i] + X[i+1:]
        record(9, Y, 10, X)
        for j in range(i,10):
            record(10, Y[:j]+Y[j+1:], 1, X)

assert quotient_atoms == [(b,)*p for b in range(1,p)]
assert sum(hist.values()) == atoms * comb(21,2)
print("cyclic length-11 atoms:", len(quotient_atoms), "all constant and nonzero")
print("normalized atoms:", atoms, "indexed deletions:", sum(hist.values()),
      "distinct normalized remainders:", holes.cache_info().currsize)
print("(horizontal deletions, hole count, containing nonorigin lines): indexed cases")
for key, value in sorted(hist.items()):
    e, xs, H = examples[key]
    print(key, value, "example e, xs, H:", e, xs, sorted(points(H)))

labels = tuple(range(1,8))
quads = [q for q in combinations(labels,4) if reduce(xor,q) == 0]
A = Matrix([[int(i in q) for i in labels] for q in quads])
d = int(A.det())
assert len(quads) == 7 and d % p
triples = Counter(reduce(xor,t) for t in combinations(labels,3))
assert set(triples) == set(range(8))
endpoint_solutions = [(s,c,u) for s in range(p) for c in range(1,p) for u in range(p)
                      if all(v % p == 0 for v in (4*s+c, 3*s+u+c, 3*s-u+c))]
print("quadruples:", quads, "det:", d, "triple counts by XOR:", sorted(triples.items()))
print("endpoint solutions with c nonzero:", endpoint_solutions)

checks = Counter()
for h in range(11,22):
    cap = 21-h
    for before in range(cap+1):
        for size in range(1,cap+1):
            if before+size > cap:
                assert 22-h <= before+size <= 22
    for r in (19,20):
        z = 40-h-r
        if not 0 <= z <= cap:
            continue
        for broken in range(1 + int(r == 19)):
            pads = {i+j for i in range(h-broken+1) for j in (0,z)}
            for used in range(r+1):
                assert 20-used in pads, (h,r,z,broken,used)
                checks[r,broken] += 1
print("padding checks (remainder length, broken pair):", sorted(checks.items()))
```
