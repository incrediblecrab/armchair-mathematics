```python
from itertools import combinations
from math import comb

n = 12
N = 1 << n
full = N - 1
pair = 0b11

# An integer row on the negative indicator h(x)=(1-f(x))/2.
def coefficient(x):
    w = x.bit_count()
    t = (x & pair).bit_count()
    if w == 0: return 21
    if w == 1: return -6 - 15*t
    if w == 2: return 1 + 5*t + 10*(t == 2)
    if w == 3: return -int(t > 0) - 5*(t == 2)
    if w == 4: return int(t == 2)
    return 0

row = [coefficient(x) for x in range(N)]
assert sum(row) == 0
# For antipodal h, <row-row∘complement,h> = 2<row,h>.
spectrum = [row[x] - row[full ^ x] for x in range(N)]
for j in range(n):
    bit = 1 << j
    for x in range(N):
        if not (x & bit):
            a, b = spectrum[x], spectrum[x | bit]
            spectrum[x], spectrum[x | bit] = a+b, a-b

levels = {s.bit_count() for s,v in enumerate(spectrum) if v}
print("Nonzero levels of antisymmetrized certificate row:", sorted(levels))
assert levels <= {7, 9, 11}

# Thus <row,h>=0 for both profiles. Mod 5 with h(empty)=0:
# q(E) = H1-H2 + m(E) (mod 5), for every pair E by permutation,
# where q counts negative 4-sets containing E and m negative triples meeting E.
pairs = [sum(1 << i for i in t) for t in combinations(range(n), 2)]
triples = [sum(1 << i for i in t) for t in combinations(range(n), 3)]

# Profile 1: fix the unique negative triple. Every disjoint E has m(E)=0.
T = 0b111
lb = sum((3-9) % 5 for E in pairs if not (T & E))
available = 9 * comb(4, 2)
assert lb > available
print("Profile 1: sum_E q(E) >=", lb, "but equals", available)

# Profile 2: fix the unique negative 4-set Q. For every placement of a
# negative triple T there is an E not contained in Q and disjoint from T.
# Then q(E)=0 and at most the other three negative triples meet E.
Q = 0b1111
min_witnesses = min(sum(not (E & T) and (E & Q) != E for E in pairs)
                    for T in triples)
residues = {(4-13+m) % 5 for m in range(4)}
assert min_witnesses > 0 and 0 not in residues
print("Profile 2: at least", min_witnesses, "witness pairs per triple;",
      "q(E)=0 but its possible residues are", sorted(residues))
```
