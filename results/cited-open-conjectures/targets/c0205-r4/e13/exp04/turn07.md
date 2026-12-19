```python
from collections import Counter
from itertools import combinations

seed = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
heavy = [(u,v) for u in range(7,14) for v in range(7) if seed[u] >> v & 1]
assert len(heavy) == 13

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def switches(lo):
    part = range(lo,lo+7)
    for u,x in combinations(part,2):
        for v in part:
            for y in part:
                if (u != y and x != v and v != y
                    and seed[u] >> v & 1 and seed[x] >> y & 1
                    and not (seed[u] >> y & 1 or seed[x] >> v & 1)):
                    yield u,v,x,y

# A shore wholly inside P on sheet 0 has only fixed outgoing arcs.
# Dually a shore wholly inside Q on sheet 1 has only fixed incoming arcs.
# Their boundaries give signing-independent deletion certificates.
def fixed_shore(sw, lo):
    a = list(seed)
    u,v,x,y = sw
    a[u] ^= (1<<v)|(1<<y)
    a[x] ^= (1<<v)|(1<<y)
    if lo:
        a = [sum(1<<i for i in range(14) if m>>j & 1)
             for j in range(14) for m in [0]] if False else [
             sum(1<<i for i,row in enumerate(a) if row>>j & 1) for j in range(14)]
    best = None
    for z in range(1,128):
        W = z << lo
        N = 0
        for i in bits(W):
            N |= a[i]
        N &= ~W
        entry = (N.bit_count(),W,N)
        if best is None or entry < best:
            best = entry
    return best

good = []
for lo,label in [(0,"P sheet 0 outgoing"),(7,"Q sheet 1 incoming")]:
    candidates = list(switches(lo))
    assert len(candidates) == 43
    bad, mins = [], Counter()
    for sw in candidates:
        d,W,N = fixed_shore(sw,lo)
        mins[d] += 1
        if d <= 3:
            offset = 14 if lo else 0
            bad.append((sw,tuple(i+offset for i in bits(W)),
                        tuple(i+offset for i in bits(N))))
    good.append(len(candidates)-len(bad))
    print(label, "minimum fixed-shore boundary -> switches:", sorted(mins.items()))
    print("Bad switches (base swap, lifted shore, lifted deletion set):", bad)

# Compute the pure-sheet obstruction both ways, by actual covers and by
# disjoint crossed edges. A cover of the 0->1 crossings blocks all 0->1 travel.
covers = []
for d in range(4):
    for S in combinations(range(14),d):
        covers.append(sum(1<<j for j,(u,v) in enumerate(heavy) if u in S or v in S))
assert len(covers) == 470
match4 = [sum(1<<j for j in J) for J in combinations(range(13),4)
          if len({heavy[j][0] for j in J}) == len({heavy[j][1] for j in J}) == 4]
small_cover = [any(not (s & ~m) for m in covers) for s in range(8192)]
scores = Counter()
for s in range(8192):
    ms = [m for m in match4 if not (m & ~s)]
    assert bool(ms) != small_cover[s]
    if not ms:
        continue
    indispensable = {j for j in bits(s) if small_cover[s ^ (1<<j)]}
    assert indispensable == {j for j in bits(s) if all(m >> j & 1 for m in ms)}
    scores[2*len(indispensable)] += 1

actual = Counter({0:6096568,2:566048,4:1061340,6:1273608,8:798532})
pairs = good[0]*good[1]
upper = pairs*sum(scores.values())
print("Fixed-shore-admissible switch pairs:", pairs, "of", 43**2)
print("Crossing-admissible signings by pure-sheet score:", sorted(scores.items()))
print("Product upper bound on strong graphs:",upper,
      "exact strong count from the full cut enumeration:",sum(actual.values()),
      "slack:",upper-sum(actual.values()))
assert upper >= sum(actual.values())
if upper == sum(actual.values()):
    predicted = Counter({k:pairs*v for k,v in scores.items()})
    assert predicted == actual
    print("Exact factorization verified: both switch tests and a crossed 4-matching",
          "are jointly necessary and sufficient for strong 4-connectivity.",
          "The product histogram also recovers every strong heavy-critical score.")
```
