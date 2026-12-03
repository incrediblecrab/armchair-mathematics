```python
from itertools import combinations, permutations, product
from collections import Counter
from math import prod

A = [tuple((i+k) % 8 for k in range(5)) for i in range(8)] + [tuple(range(3,8))]*2
B = [tuple(i for i,row in enumerate(A) if j in row) for j in range(8)]
assert list(map(len,B)) == [5,5,5,7,7,7,7,7]

# Forward rim-edge words. Check the matching and induced-matching definitions
# on each rim with a separate pendant 0-join at each port.
def local(word):
    n = len(word)
    E = {(i,(i+1)%n):c for i,c in enumerate(word)}
    E.update({(i,n+i):0 for i in range(n)})
    for c in range(6):
        F = {e for e in E if E[e] == c}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {e for e in E if set(e) <= U} == F
    return tuple(frozenset({word[i-1],word[i]} - {1}) for i in range(n))

cap = local((4,1,5,1,4,1,5))
assert cap[0] == {4,5} and all(len(x)==1 for x in cap[1:])
for s in (4,5):
    pc = local((s,1,2,1,3))
    assert [i for i,x in enumerate(pc) if x & {4,5}] == [0,1]

# Normalize each triangle heptagon: next triangle neighbor at slot 0,
# previous at slot d. Starting the heptagon word at row r makes just
# that port double. Record which r give opposite bits at the triangle ports.
D = {}
for j,d in product(range(3),range(1,4)):
    masks = set()
    for perm in permutations(B[j]):
        slots = dict(zip(perm, [p for p in range(7) if p not in (0,d)]))
        masks.add(sum(1<<r for r,p in slots.items() if cap[-p] != cap[(d-p)%7]))
    D[j,d] = sorted(masks)
print("triangle start-mask counts by column/distance:",
      [[len(D[j,d]) for d in (1,2,3)] for j in range(3)])

# Choose distinct start rows for B0,B1,B2. Put every other start at A8 or A9.
# Each row hit by a double needs a consecutive pair with EQUAL singleton
# B-colors: use the opposite s in s1213. Unhit rows have such a pair by parity.
S = [s for s in product(*B[:3]) if len(set(s)) == 3]
ALL = (1<<len(S))-1
def edges(order):
    return [tuple(sorted((v,order[(i+1)%len(order)]))) for i,v in enumerate(order)]

P = list(combinations(range(3,8),2))
pairings = [(a,b) for a,b in combinations(P,2) if not set(a)&set(b)]
orders = [(3,)+p for p in permutations(range(4,8)) if p[0]<p[-1]]
assert len(orders)==12 and len(pairings)==15

# Choose disjoint consecutive pairs a,b on A8,A9. Start peripherals in a
# at A9, the others at A8. The equalities on a,b merge their flip variables
# up to fixed offsets. Triangle inequalities merge B0,B1,B2 similarly;
# they are consistent iff the three local opposite bits have odd parity.
# Three further equalities suffice if independent after these contractions.
def good(pairing, s):
    a,b = pairing
    group = {0:0,1:0,2:0, a[0]:1,a[1]:1, b[0]:2,b[1]:2}
    H = []
    for j,r in enumerate(s):
        # Deleting the one double port leaves a path on the four others,
        # in EVERY cyclic order. Its edges therefore span this whole set.
        H.append({group.get(k,3) for k in A[r] if k!=j})
    for mask in range(1,8):
        comp = [{k} for k in range(4)]
        for i,h in enumerate(H):
            if (mask>>i)&1:
                touch = [x for x in comp if x & h]
                comp = [x for x in comp if not x & h] + [set.union(*touch)]
        # Graphic-matroid independent transversal criterion (Rado):
        # all subsets of the three path-edge sets must have sufficient rank.
        if 4-len(comp) < mask.bit_count():
            return False
    return True

G = {p:sum(1<<i for i,s in enumerate(S) if good(p,s)) for p in pairings}
def possible(x,y):
    return {tuple(sorted((a,b))) for a,b in product(edges(x),edges(y))
            if not set(a)&set(b)}
def union(ms):
    out = 0
    for m in ms: out |= m
    return out
def intersect(ms):
    out = ALL
    for m in ms: out &= m
    return out

R = [union(G[p] for p in possible(x,y)) for x,y in product(orders,repeat=2)]
common = intersect(R)
anypair = intersect(G.values())
print("distinct starts:",len(S), "good for each peripheral pairing:",
      [m.bit_count() for m in G.values()])
print("good start counts by A8,A9 orders:",sorted(Counter(m.bit_count() for m in R).items()),
      "common to all order pairs:",common.bit_count(),
      "work with every disjoint pairing:",anypair.bit_count())

def odd(t):
    return sum(1<<i for i,s in enumerate(S)
               if sum((m>>r)&1 for m,r in zip(t,s))%2)
worst = {}
oddsets = set()
holes = 0
for ds in product((1,2,3),repeat=3):
    sig = [odd(t) for t in product(*(D[j,d] for j,d in enumerate(ds)))]
    oddsets.update(sig)
    counts = [(v&m).bit_count() for v in sig for m in R]
    worst[ds] = min(counts)
    holes += counts.count(0)
    print("distances",ds,"signatures",len(sig),"minimum usable start triples",min(counts))
print("uncovered (distance/signature/peripheral-order) cells:",holes)
print("minimum usable triples if required common:",min((v&common).bit_count() for v in oddsets),
      "if required good for every disjoint pairing:",min((v&anypair).bit_count() for v in oddsets))

# Look for a short certificate list that doesn't depend on A8,A9 orders.
for name,mask in [('every pairing',anypair),('every order pair',common)]:
    left = set(oddsets)
    chosen = []
    while left:
        eligible = [i for i in range(len(S)) if mask>>i&1]
        if not eligible: break
        i = max(eligible,key=lambda i:sum((v>>i)&1 for v in left))
        rem = {v for v in left if not (v>>i)&1}
        if rem == left: break
        chosen.append(S[i])
        left = rem
    print(name,"greedy start list:",chosen,"uncovered parity masks:",len(left))
print("labeled cyclic layouts modulo independent rim dihedral actions:",12**10*360**8)
```
