```python
from itertools import product
from collections import Counter

def partitions(mask):
    if not mask:
        yield ()
        return
    bit = mask & -mask
    s = mask
    while s:
        if s & bit:
            for tail in partitions(mask ^ s):
                yield (s,) + tail
        s = (s - 1) & mask

def intparts(n, ceiling):
    if not n:
        yield ()
    for i in range(1, min(n, ceiling) + 1):
        for p in intparts(n-i, i):
            yield (i,) + p

def run(k):
    # First test the path planting at k=4, then the prescribed k=5 case.
    # g disjoint LL entries and g disjoint HH paths, each leaf-center-center-leaf.
    # Relax a cyclic interval to an arbitrary shore; an exclusion is then stronger.
    g = k + 1
    F = (1 << g) - 1
    H = [((1 << i) | (1 << (g+i))) for i in range(g)] + [1 << i for i in range(g)]
    pure = 0
    for U in range(1, 1 << (2*g)):
        ids = [i for i in range(2*g) if U >> i & 1]
        seen = repeat = 0
        for i in ids:
            repeat |= seen & H[i]
            seen |= H[i]
        # At a pure high-row shore the HH neighbors alone use |seen|
        # columns. The low columns must accommodate every residual row degree.
        if seen.bit_count() + max(k+2-H[i].bit_count() for i in ids) <= len(ids)+k:
            pure += (seen & ~repeat).bit_count()
    print("k", k, "pure private HH possibilities, either orientation:", pure)
    assert pure == 0

    # For a mixed cut let R be the LL labels in its low rows and T the
    # selected LL-free low rows. Expansion gives |N_H(R,T)| >= k+|T|.
    # The dual bound at the low columns and |I|+|J|=n-k+1 force equality
    # on both sides, and the column-side LL labels are exactly F\R.
    # The function |N_H(X)| - #(free rows in X) is submodular and >= k
    # on every nonempty low-row subset. Its maximal equality sets partition
    # the low rows: singletons are tight, intersecting tight sets have tight union.
    # Test if one such block can hold ALL g LL labels. Every high column must
    # miss a matched low row, because its incident HH edge needs a mixed cut.
    reasons = Counter()
    full_survive = []
    for t in range(g+1):
        v = g+1-t  # high columns outside the tight neighborhood
        for c in range(max(0,v-g), min(g,v)+1):
            leaves = v-c
            if (2*g-v)*(g-1) < g*k:
                reasons["inside columns cannot hold matched edges"] += 1
            elif (c and k>g-t) or (leaves and g>g-t):
                reasons["outside column exceeds remaining free rows"] += 1
            elif g-t >= 2 and (c if k==g-t else 0)+(leaves if g==g-t else 0) >= g:
                # Two outside free rows forced to have identical g neighbors.
                reasons["two free rows violate expansion"] += 1
            else:
                full_survive.append((t,c,leaves))
    print("all-label tight block:", dict(reasons), "survivors", full_survive)
    assert not full_survive

    # Enumerate both induced partitions of LL labels. In a path, label the
    # HH edges L,M,R so L,M share a column and M,R share a row. At a shared
    # column the low-row shores are disjoint; at a shared row the low-column
    # shores are disjoint (paper's Lemma 2.1 after unequal matching).
    P = [p for p in partitions(F) if len(p)>1]
    sub = {p: {r for r in range(1,F) if any(r & b == r for b in p)} for p in P}
    pairs = triples = unforced = 0
    for p,q in product(P,repeat=2):
        domains = sub[p] & {F ^ s for s in sub[q]}
        hit = False
        for m in domains:
            left = [l for l in domains if not l & m]
            right = [r for r in domains if (r | m)==F]
            for l,r in product(left,right):
                hit = True
                triples += 1
                # If both unions cover all labels, the central high column
                # misses ALL matched low rows, and dually for the central row.
                unforced += ((l | m)!=F or (m & r)!=0)
        pairs += hit
    print("nontrivial partition pairs / compatible pairs / path label triples /",
          "triples not forcing both central exclusions:", len(P)**2,pairs,triples,unforced)
    assert triples and not unforced

    # Consequently in either half all matched low rows send k edges to g
    # leaf high columns. Each leaf must miss a matched row. The g omissions
    # form a permutation, made diagonal here. Each leaf now takes one free row;
    # each center omits one free row. The two assignments have equal fiber
    # counts (free row degree g). Up to independent leaf/center permutations
    # and renaming rows, a partition of g describes the entire half.
    result = Counter()
    for part in intparts(g,g):
        allocation = [i for i,d in enumerate(part) for _ in range(d)]
        rows = [((F ^ (1<<i)) << g) for i in range(g)]
        for i in range(g):
            owned = sum(1<<j for j,x in enumerate(allocation) if x==i)
            rows.append((F ^ owned) | (owned << g))
        unions = [0]*(1 << (2*g))
        best = -1
        for x in range(1,len(unions)):
            bit = x & -x
            unions[x] = unions[x^bit] | rows[bit.bit_length()-1]
            t = (x>>g).bit_count()
            delta = unions[x].bit_count() - t
            if delta < k:
                result["fails low-set expansion"] += 1
                break
            if delta==k and unions[x].bit_count()<2*g:
                best = max(best,(x&F).bit_count())
        else:
            result["passes low-set expansion; max tight LL count "+str(best)] += 1
    print("all forced half types:",dict(result))
    # No completed filling needs a contraction check if the two shores cannot
    # even cover all g LL labels. No symmetry on completed fillings was imposed.
    assert all(s=="fails low-set expansion" or int(s.split()[-1])*2<g for s in result)

for k in (4,5):
    run(k)
```
