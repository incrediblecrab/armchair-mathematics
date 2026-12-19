```python
from itertools import combinations, permutations, product
from collections import Counter
from math import prod

# Relax only the proposed template: partition K5 into a triangle and a pair.
# The triangle's heptagons use 4/5, the pair's use 2/3. Start each heptagon
# at a B in the other group, so every A sees only a singleton.
def cycles(xs):
    h, *t = sorted(xs)
    return [(h,) + p for p in permutations(t) if p[0] < p[-1]]

word = (4,1,5,1,4,1,5)
seen = [set((word[t-1],word[t])) - {1} for t in range(7)]
assert seen[0] == {4,5}
bit = [None] + [next(iter(s)) - 4 for s in seen[1:]]
B = set(range(5))
triangles = list(combinations(range(5),3))
fixed = []
local_hist = Counter()
for i in range(5):
    other = sorted(B - {i})
    pairs = list(combinations(other,2))
    records = Counter()
    for row in cycles(set(range(8)) - {i}):
        rec = []
        for j,k in pairs:
            # XOR of singleton bits at the two within-triangle ports when
            # starting at either of the two opposite-group B ports.
            par = {bit[(row.index(j)-row.index(t)) % 7] ^
                   bit[(row.index(k)-row.index(t)) % 7]
                   for t in B - {i,j,k}}
            rec.append(next(iter(par)) if len(par) == 1 else 2)
        records[tuple(rec)] += 1
        if i == 0:
            local_hist[rec.count(2)] += 1
    fixed.append([(dict(zip(pairs,rec)),mult) for rec,mult in records.items()
                  if 2 not in rec])
print("Flexible neighbor pairs per heptagon -> count among 360 B orders:",
      sorted(local_hist.items()))
print("Numbers of locally all-fixed records and orders:",
      [(len(x),sum(m for _,m in x)) for x in fixed])

# One flexible pair is sufficient: choose that triangle, make its parity
# sum odd, and propagate swaps around it. Otherwise check the ten triangles.
def all_bad(prefix):
    if len(prefix) == 5:
        return 1
    k = len(prefix)
    total = 0
    for rec,m in fixed[k]:
        rows = prefix + [rec]
        if all(not (rows[a][b,k] ^ rows[b][a,k] ^ rec[a,b])
               for a,b in combinations(range(k),2)):
            total += m * all_bad(rows)
    return total
bad = all_bad([])
print("B tuples with NO feasible triangle/pair split:",bad,"of",360**5,
      flush=True)

# A pentagon has a single forbidden strong color at each port. Can its
# forward rim edges be colored with two 1s and three distinct strong colors?
Awords = sorted(set(permutations((1,1,2,3,4))))  # build all strong palettes below
Awords = sorted({w for cols in combinations(range(2,6),3)
                for w in permutations((1,1)+cols)
                if all(w[t]!=1 or w[t-1]!=1 for t in range(5))})
ah = Counter()
for forbidden in product(range(2,6),repeat=5):
    n = sum(all(forbidden[t] not in (w[t-1],w[t]) for t in range(5)) for w in Awords)
    ah[n] += 1
print("A-extension count -> frequency among all 4^5 singleton records:",sorted(ah.items()))

# Rebuild a previously verified five-vertex obstruction to the original
# template; construct and endpoint-check the new-template certificate.
orders = [tuple(map(int,s)) for s in
          ('1325647','0247365','0413576','0467215','0321576','01234','01234','01234')]
def bpatterns(i,group,palette):
    row = orders[i]
    for start in sorted(B - set(group)):
        p = row.index(start)
        for flip in range(2):
            w = tuple(1 if (x:=word[(t-p)%7]) == 1 else palette[(x-4)^flip]
                      for t in range(7))
            caps = {j:set((w[t-1],w[t]))-{1} for t,j in enumerate(row)}
            yield w,caps
def solve_group(group,palette):
    for pats in product(*(bpatterns(i,group,palette) for i in group)):
        cap = dict(zip(group,(p[1] for p in pats)))
        if all(cap[i][j].isdisjoint(cap[j][i]) for i,j in combinations(group,2)):
            return dict(zip(group,pats))

for tri in triangles:
    pair = tuple(sorted(B-set(tri)))
    a,b = solve_group(tri,(4,5)), solve_group(pair,(2,3))
    if not a or not b:
        continue
    pats = a | b
    ws = [pats[i][0] for i in range(5)]
    for j in range(5,8):
        forb = [pats[i][1][j] for i in orders[j]]
        assert all(len(s)==1 for s in forb)
        ws.append(next(w for w in Awords if all(not (s & {w[t-1],w[t]})
                                                for t,s in enumerate(forb))))
    edges,colors = [],[]
    for i,(row,w) in enumerate(zip(orders,ws)):
        for t,c in enumerate(w):
            edges.append(frozenset(((i,t),(i,(t+1)%len(row)))))
            colors.append(c)
    for i,row in enumerate(orders):
        for t,j in enumerate(row):
            if i<j:
                edges.append(frozenset(((i,t),(j,orders[j].index(i)))))
                colors.append(0)
    assert len(set(edges))==75 and len(set.union(set(),*edges))==50
    for c in range(6):
        F = {e for e,z in zip(edges,colors) if z==c}
        U = set.union(set(),*F)
        assert len(U)==2*len(F)
        if c>=2:
            assert {e for e in edges if e<=U}==F
    print("Verified sample: triangle",tri,"forward words",
          [''.join(map(str,w)) for w in ws],"all joins 0; sizes",
          [colors.count(c) for c in range(6)])
    break
```
