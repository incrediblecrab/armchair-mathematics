```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd, comb

N = 12
def step(x, y):
    d = (y-x) % N
    return min(d, N-d)

def mask_of(steps):
    return sum(1 << (s-1) for s in set(steps))

def steps_of(mask):
    return tuple(s for s in range(1, 7) if mask & (1 << (s-1)))

connected = [m for m in range(1, 64) if gcd(N, *steps_of(m)) == 1]

# Index exact face obstructions for signed affine maps on the graph.
# A graph cycle has only one Lawrence relation. If h sends that
# relation to its negative, h exchanges the two triangulations of the face.
witness = {}
def record(v):
    r = len(v)
    m = mask_of(step(x, y) for x, y in zip(v, v[1:] + v[:1]))
    for u in (1, 5, 7, 11):
        uv = tuple((u*x) % N for x in v)
        for j, c in enumerate(v):  # h(0)=c must belong to v
            for direction in (1, -1):
                key = (m, u, c, -direction)
                if key in witness:
                    continue
                if all((uv[i]+c) % N == v[(j+direction*i) % r]
                       for i in range(1, r)):
                    witness[key] = v

for r in range(3, 7):
    for tail in permutations(range(1, N), r-1):
        if tail[0] < tail[-1]:
            record((0,) + tail)
for s in range(1, 6):
    record(tuple((k*s) % N for k in range(N//gcd(N, s))))

def obstruction(mask, elements):
    hits = [(len(v), v, u, c, d) for (a, u, c, d), v in witness.items()
            if (a & mask) == a and (u, c, d) in elements]
    return min(hits) if hits else None

plain = {(1, c, 1) for c in range(N)}
twisted = {(1, c, (-1)**c) for c in range(N)}
remaining = [m for m in connected if m.bit_count() >= 2
             and not obstruction(m, plain)]
assert len(remaining) == 25
print("Global-flip-twisted translation: excluded / connected:",
      sum(bool(obstruction(m, twisted)) for m in connected), "/", len(connected))
print("Natural translation survivors after square and face filters:", len(remaining))
for u in (1, 5, 7, 11):
    for sign in (-1, 1):
        if (u, sign) == (1, 1):
            continue
        compatible = [m for m in remaining
                      if mask_of(step(0, u*s) for s in steps_of(m)) == m]
        coset = {(u, c, sign) for c in range(N)}
        results = [(steps_of(m), obstruction(m, coset)) for m in compatible]
        print("extra multiplier, global sign:", (u, sign),
              "compatible:", len(results),
              "excluded by reversed circuit:", sum(w is not None for _, w in results),
              "surviving step sets:", [s for s, w in results if w is None])
        if u in (5, 7):
            print("  S=(1,5) witness (length, cycle, u, shift, global sign):",
                  dict(results).get((1, 5)))

# Independent Definition 2.10 check on the smallest at-girth multiplicity.
# At integral edge heights y the x-fiber is the incidence zonotope
# A[0,y]. Every lattice point has an integer preimage, by total
# unimodularity. Enumerate endpoint sums and deduplicate, not forests.
S = (1, 2)
E = [(i, s) for s in S for i in range(N)]
def fixed_count(k, q):
    if k % q:
        return 0
    shift = N // q
    def translate(e):
        return ((e[0] + shift) % N, e[1])
    orbits, left = [], set(E)
    while left:
        e = min(left)
        O = []
        while e in left:
            left.remove(e)
            O.append(e)
            e = translate(e)
        assert len(O) == q
        orbits.append(O)
    # Balanced base-9 encoding is injective for coordinates in [-3,3].
    def col(e):
        i, s = e
        return 9**((i+s) % N) - 9**i
    total = 0
    for I in combinations_with_replacement(range(len(orbits)), k//q):
        columns = [e for j in I for e in orbits[j]]
        pts = {(0, 0)}
        for e in columns:
            a, b = col(e), col(translate(e))
            pts |= {(x+a, gx+b) for x, gx in pts}
        total += sum(x == gx for x, gx in pts)
    return total

check = []
for q in (1, 2, 3, 4, 6, 12):
    L = tuple(fixed_count(k, q) for k in range(4))
    # Homogeneous lattice: vertex augmentation module plus edge module.
    # D_q=(1-t^q)^((12+24)/q)/(1-t).
    D = [sum((-1)**j * comb(36//q, j) for j in range(k//q+1))
         for k in range(4)]
    h3 = sum(D[j]*L[3-j] for j in range(4))
    check.append(h3)
    print("order:", q, "fixed counts k=0..3:", L, "det k=0..3:", D, "h3:", h3)
assert check == [443, 7, 5, 1, 1, 1]
print("Exact Definition 2.10 group sum:", sum(w*h for w, h in
      zip((1, 1, 2, 2, 2, 4), check)))
```
