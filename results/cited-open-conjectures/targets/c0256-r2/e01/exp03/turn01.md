```python
from itertools import product, combinations
from collections import Counter

m, N = 256, 512
I = set(range(88, 168))  # projections i+8h where doubles are allowed
assert all((a+b) % m not in I for a in I for b in I)
assert 128 in I

def lifts(a):
    a %= m
    return (a, a+m)

# Use the repeated-generator cube clauses B3(x,x,z). If these alone
# contradict the size requirement, the full cube system is UNSAT.
R = list(range(-39, 40, 2))
groups, overlap = {}, {}
checked = 0
for r in R:
    groups[r] = {r % m, (r+128) % m, (2*r) % m}
    assert len(groups[r]) == 3 and 128 not in groups[r]
    counts = []
    for q in (r % m, (r+128) % m):
        starts = [a for a in I if (a+2*q) % m in I]
        counts.append(len(starts))
        for a in starts:
            for x, b in product(lifts(q), lifts(a+q)):
                z = (b-x) % N
                edge = {t % N for t in (x,x,z,2*x,x+z,x+z,2*x+z)}
                assert edge == {x, 2*x % N, z, b, (b+x) % N}
                assert z in lifts(a) and (b+x) % N in lifts(a+2*q)
                checked += 1
    assert counts == [80-2*abs(r)]*2
    overlap[r] = min(counts)
    assert {(2*q) % N for q in (r % m, (r+128) % m)} == set(lifts(2*r))
assert all(groups[r].isdisjoint(groups[s]) for r,s in combinations(R,2))
print("Local seven-sum clauses checked (with multiplicity):", checked)

# d = number of projections in I not doubled; e = number of empty
# projections overall. Size = (256-e)+(80-d). The forced empty 128
# contributes to both d and e. For step q, at most 2d+e starts are
# spoiled: a or a+2q not doubled, or a+q empty. Any surviving start
# forbids selecting both x and 2x, for each lift x of q. Applying this
# to q=r and r+128 forces at least one empty projection in groups[r].
def required_empties(d,e):
    return 1 + sum(n > 2*d+e for n in overlap.values())

target = [(d,e) for d in range(1,81) for e in range(1,257)
          if 336-d-e >= 321]
worst = max(2*d+e for d,e in target)
forced = [r for r in R if overlap[r] > worst]
print("At size >=321: count pairs (d,e) =", len(target),
      "; max e =", max(e for d,e in target), "; max 2d+e =", worst)
print("Disjoint forced-hole groups indexed by r =", forced,
      "; including 128, need at least", 1+len(forced), "empties")
print("Surviving count pairs:", [(d,e) for d,e in target if e >= required_empties(d,e)])
remaining = [(336-d-e,d,e) for d in range(1,81) for e in range(1,257)
             if e >= required_empties(d,e)]
upper = max(s for s,d,e in remaining)
print("Upper bound from this count alone:", upper,
      "; count pairs not ruled out there:", [(d,e) for s,d,e in remaining if s==upper])

# Check the proposed one-bit lift on every possible low-digit triple.
pairs = list(combinations(range(3),2))
states = Counter()
for u in product(range(8),repeat=3):
    c = tuple((u[i]+u[j])//8 for i,j in pairs)
    t = sum(u)//8
    if t == 0:
        bits = (0,0,0)
    elif t == 2:
        bits = (1,1,1)
    elif all(c):
        bits = (1,1,0)
    else:
        k = next(k for k in range(3) if all(not v or k in p for v,p in zip(c,pairs)))
        bits = tuple(int(i==k) for i in range(3))
    assert tuple((bits[i]+bits[j]+v)//2 for (i,j),v in zip(pairs,c)) == c
    assert (sum(bits)+t)//2 == t
    states[t] += 1
print("Carry-preserving low triples by total carry:", sorted(states.items()))
```
