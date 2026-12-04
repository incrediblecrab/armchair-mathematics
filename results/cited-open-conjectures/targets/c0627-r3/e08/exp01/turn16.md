```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod

# Independently verify the dense end of the actual 18-pair packing.
# It suffices to treat exactly 42 distinct parity sites. Choose three
# preliminary parallel-pair directions, leaving 30 sites. Unlike the
# cube-slicing calculation, this step uses just the cut spectrum.
n = 42
triples = Counter()
for u, v, w in permutations(range(1, 64), 3):
    if w != u ^ v:
        triples[(u & 1) + (v & 1) + (w & 1)] += 1
total = sum(triples.values())
assert total == 63*62*60

# A cut of minority size a has squared Walsh coefficient (42-2a)^2.
# Parseval gives the total budget over all 63 nontrivial cuts.
# For a=10 demand at least two crossing directions; for 11..14
# demand at least one. All other cuts automatically retain >=3
# sites per side after 12 deletions.
budget = 64*n - n*n
sizes = tuple(range(n-32, 15))
weights = [(n-2*a)**2 for a in sizes]
cost = [triples[0] + (triples[1] if a == 10 else 0) for a in sizes]
worst, worst_profile = max(
    (sum(k*c for k,c in zip(p,cost)), p)
    for p in product(*(range(1+budget//w) for w in weights))
    if sum(k*w for k,w in zip(p,weights)) <= budget
)
assert worst < total
print("42 sites: independent ordered triples by crossings of one cut", sorted(triples.items()))
print("Parseval budget", budget, "worst union bound", worst, "of", total,
      "at cut counts (10..14)", worst_profile, "guaranteed good triples", total-worst)
for j in range(3):
    # Every specified direction has this many disjoint edges available.
    assert n-4*j-32 >= 2
for a in range(10,22):
    for crossing in range(4):
        if a == 10 and crossing < 2 or 11 <= a <= 14 and crossing == 0:
            continue
        left = a - (12-2*crossing)
        assert left >= 1 and (crossing != 0 or left >= 3)

# The 30 remaining sites span F2^6. Modulo the preliminary direction
# space F of dimension three, every quotient cut has >=3 sites on
# either side. Replay the remaining packing lemma, counting all labelled
# supports, not just representatives. Also replay the 32-site lemma.
def extend(span, x):
    return span | sum(1 << (i ^ x) for i in range(8) if span >> i & 1)

edges = {v: [(x, x^v) for x in range(8) if x < (x^v)] for v in range(1,8)}

@lru_cache(maxsize=200000)
def win(p, span):
    for v, es in edges.items():
        if span >> v & 1:
            continue
        weights = [p[x]*p[y] for x,y in es]
        if sum(weights) <= 8:
            continue
        sp = extend(span,v)
        if sp == 255:
            return True
        # A collection of quotient edges with >8 crossings contains
        # two disjoint edges of the same ACTUAL difference. Test every
        # possible footprint of such a collision for the next stage.
        active = sorted([i for i in range(4) if weights[i]], key=weights.__getitem__,
                        reverse=True)
        for k in range(1,len(active)+1):
            for I in combinations(active,k):
                if sum(weights[i] for i in I) <= 8:
                    continue
                ok = True
                for i,j in combinations_with_replacement(I,2):
                    x,y = es[i]
                    if i == j and min(p[x],p[y]) < 2:
                        continue
                    q = list(p)
                    for z in es[i]+es[j]:
                        q[z] -= 1
                    if not win(tuple(q),sp):
                        ok = False
                        break
                if ok:
                    return True
    return False

def protect_frame(p, order):
    cols = [x for x in order if p[x]]
    span = 1
    charges = []
    for i,x in enumerate(cols):
        new = extend(span, x^cols[0])
        charges.append(int(i == 0 or new != span))
        span = new
    assert span == 255
    def check(i,h,q):
        if i == len(cols):
            return win(tuple(q),1)
        x,inc = cols[i],charges[i]
        k = p[x]
        # h is the dimension in F of the direction space of the prefix.
        # Reserve a frame for each prefix by extension. Its endpoint
        # charge in this column is inc+(newh-h).
        for newh in range(max(h,(k-1).bit_length()), min(3,h+k-inc)+1):
            q[x] = k-inc-newh+h
            if not check(i+1,newh,q):
                q[x] = k
                return False
        q[x] = k
        return True
    return check(0,0,list(p))

geom = [(0,1,2)+a for a in permutations(range(3,8))
        if next(x for x in a if x != 3) == 4]
assert len(geom)*1344 == factorial(8)
cuts = [[x for x in range(8) if (x&v).bit_count()%2] for v in range(1,8)]
for n in (30,32):
    stats = Counter()
    checked = 0
    for asc in combinations_with_replacement(range(9),8):
        if sum(asc) != n:
            continue
        memo = {}
        order_counts = Counter()
        for g in geom:
            pp = [0]*8
            for x,k in zip(g,reversed(asc)):
                pp[x] = k
            p = tuple(pp)
            if p not in memo:
                a = min(min(b,n-b) for C in cuts for b in [sum(p[x] for x in C)])
                if a <= 2:
                    memo[p] = "thin"
                elif any(protect_frame(p,g[i:]+g[:i]) for i in range(8)):
                    memo[p] = "certified"
                else:
                    memo[p] = "failed"
                checked += 1
            order_counts[memo[p]] += 1344
        stabilizer = prod(factorial(k) for k in Counter(asc).values())
        for result, orders in order_counts.items():
            assert orders % stabilizer == 0
            stats[result] += (orders//stabilizer)*prod(comb(8,k) for k in asc)
    assert sum(stats.values()) == comb(64,n) and not stats["failed"]
    print("residual sites",n,"normalized tables checked",checked,
          "labelled distinct supports for fixed F",dict(stats),
          "checksum",comb(64,n),flush=True)

# The three new directions extend the three preliminary ones to a basis.
# At least 18 sites and an affine frame remain. They supply six disjoint
# ordinary pairs with independent differences by the independent-matching
# argument. Thus every set of >=42 distinct sites has the ORIGINAL packing,
# without a four-free assumption, a hypothesis on lifts, or the 42-term base.
```
