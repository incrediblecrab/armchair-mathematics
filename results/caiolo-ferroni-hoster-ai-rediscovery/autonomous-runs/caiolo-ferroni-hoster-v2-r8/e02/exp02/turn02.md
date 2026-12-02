```python
from itertools import combinations, permutations
from collections import Counter
from math import comb

# (added indices, orbit size, binary Gamma in ascending degree), from run 1.
rows = [
    ("012", 30, (61,40300,1276739,5968287,3923939)),
    ("014", 30, (73,47432,1474286,6802505,4429313)),
    ("018", 30, (79,52675,1643941,7573208,4912304)),
    ("036", 20, (99,65791,2017354,9160642,5873435)),
    ("037", 10, (101,67564,2073867,9412862,6029462)),
    ("0123", 30, (133,75700,2239433,10016571,6373346)),
    ("0125", 10, (149,88730,2641730,11792077,7467580)),
    ("0126", 60, (175,102489,3006416,13286063,8350307)),
    ("0127", 30, (147,87009,2589381,11564962,7328942)),
    ("0146", 15, (167,96445,2829002,12527724,7891829)),
    ("0148", 60, (219,129167,3745928,16367924,10182245)),
    ("0369", 5, (275,163539,4685576,20215804,12425564)),
    ("01234", 6, (241,120288,3383756,14671237,9125828)),
    ("01235", 60, (331,175069,4914939,21085405,12951703)),
    ("01236", 30, (391,205065,5688876,24180072,14740742)),
    ("01238", 60, (315,163767,4589984,19715464,12134696)),
    ("01268", 30, (487,259409,7134044,29998046,18090784)),
    ("01269", 30, (401,212926,5917423,25147212,15318293)),
    ("01279", 6, (285,153148,4359375,18889251,11694585)),
    ("01468", 30, (473,249750,6868807,28935035,17492623)),
]
delta = (1,1004,40776,230144,176896)
expanded = tuple(sum(c*comb(9-2*k, j-k) for k,c in enumerate(delta)
                     if 0 <= j-k <= 9-2*k) for j in range(10))
euler = [1]
for n in range(2, 11):
    euler = [(j+1)*v + (n-j)*w for j,(v,w) in
             enumerate(zip(euler+[0], [0]+euler))]
assert tuple(euler) == expanded
print("H* increment per changed subset is A_10:", expanded)

V = range(6)
P = frozenset(tuple(sorted(t)) for i in range(5)
              for t in [(5,i,(i+1)%5), (i,(i+1)%5,(i+3)%5)])
missing = sorted(set(combinations(V,3))-P)
copies = {frozenset(tuple(sorted(pi[i] for i in t)) for t in P)
          for pi in permutations(V)}
print("distinct vertex images of P:", len(copies))
polys = []
counts = Counter()
for s,m,g in rows:
    support = P.union(missing[int(i)] for i in s)
    contained = [T for T in copies if T <= support]
    # Every such T necessarily changes rank 9 -> 10 by vertex symmetry.
    # Check that this exhausts the changed subsets counted in run 1.
    h = len(contained)
    assert h == (2 if s in ("0369", "01268") else 1)
    if h == 2:
        print("second projective plane on extension", s, ":", sorted(next(T for T in contained if T != P)))
    counts[h] += m
    polys.extend([g, tuple(a+h*b for a,b in zip(g,delta))])
print("labelled supports by number of changed subsets:", dict(counts))
assert sum(counts.values()) == sum(comb(10,k) for k in (3,4,5))

for a,b in [(0,1), (1,32), (1,8), (1,1), (2,1)]:
    vals = [sum(c*(-a)**j*b**(4-j) for j,c in enumerate(g)) for g in polys]
    print(f"z=-{a}/{b}: range of {b}^4 Gamma(z) = [{min(vals)}, {max(vals)}]")
```
