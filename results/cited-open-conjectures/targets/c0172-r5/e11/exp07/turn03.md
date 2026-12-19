```python
from itertools import product, combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

# Can both triples be rainbow even in a witness that survives EVERY
# marking? If so, how many fixed rim traces suffice across all geometries?
def canonical(r):
    names = {}
    return tuple(names.setdefault(c, len(names)) for c in r)

rims = [r for r in product(range(4), repeat=7)
        if canonical(r) == r
        and all(r[i-1] != r[i] for i in range(7))
        and len(set(r[1:4])) == len(set(r[4:7])) == 3]
pairs = list(combinations(range(4), 2))

def p(v,c):
    return 4*v+c+1

assumptions = [[p(i,c) for i,c in enumerate(r)] for r in rims]
def projection(word):
    faces = []
    n = 17
    for i,t in enumerate(word):
        j = (i+1) % 7
        a,b,c,d = i,j,7+j,7+i
        faces.append((14,d,c))
        if t == 0:
            faces += [(a,b,c),(a,c,d)]
        elif t == 1:
            faces += [(a,b,d),(b,c,d)]
        else:
            faces += [(n,a,b),(n,b,c),(n,c,d),(n,d,a)]
            n += 1
    fans = [(15,0,1),(15,1,2),(15,2,3),(16,0,6),(16,6,5),(16,5,4)]
    adj = [set() for _ in range(n)]
    for f in faces+fans:
        for i,j in combinations(f,2):
            adj[i].add(j)
            adj[j].add(i)
    clauses = []
    for v,nb in enumerate(adj):
        clauses.append([p(v,c) for c in range(4)])
        clauses.extend([[-p(v,c),-p(v,d)] for c,d in pairs])
        assert len(nb) >= 3
        clauses.extend([[p(j,c) for j in nb for c in pair] for pair in pairs])
    for i,j in {tuple(sorted(e)) for f in faces for e in combinations(f,2)}:
        clauses.extend([[-p(i,c),-p(j,c)] for c in range(4)])
    good = 0
    with Solver(name='g4', bootstrap_with=clauses) as s:
        for k,r in enumerate(rims):
            if s.solve(assumptions=assumptions[k]):
                if not good:
                    m = set(s.get_model())
                    phi = [next(c for c in range(4) if p(v,c) in m) for v in range(n)]
                    assert tuple(phi[:7]) == r
                    assert all(len({phi[j] for j in nb}) >= min(3,len(nb)) for nb in adj)
                    assert all(len({phi[j] for j in f}) == 3 for f in faces)
                good |= 1 << k
    return good

reverse_index = [rims.index(canonical((r[0],)+r[:0:-1])) for r in rims]
rows = {}
for w in product(range(3), repeat=7):
    wr = tuple((1,0,2)[t] for t in reversed(w))
    if w > wr:
        continue
    bits = projection(w)
    rb = sum(1 << j for i,j in enumerate(reverse_index) if bits >> i & 1)
    if w == wr:
        assert rb == bits
    rows[w],rows[wr] = bits,rb

assert len(rows) == 2187
hist = Counter(b.bit_count() for b in rows.values())
print("Canonical double-rainbow rims:", len(rims))
print("Counts of labelled geometries by number of marking-independent double-rainbow traces:",
      sorted(hist.items()))
if 0 in hist:
    print("First geometry failing this stronger test:", next(w for w,b in rows.items() if not b))
else:
    # Each hard clause requires at least one selected rim to cover its word.
    masks = []
    for b in sorted(set(rows.values()), key=int.bit_count):
        if not any((a & b) == a for a in masks):
            masks.append(b)
    f = WCNF()
    for b in masks:
        f.append([i+1 for i in range(len(rims)) if b >> i & 1])
    for i in range(len(rims)):
        f.append([-i-1], weight=1)
    with RC2(f) as opt:
        chosen = [i-1 for i in opt.compute() if 1 <= i <= len(rims)]
        assert len(chosen) == opt.cost
    selection = sum(1 << i for i in chosen)
    assert all(b & selection for b in rows.values())
    print("Minimum fixed palette size:", len(chosen))
    for i in chosen:
        print("rim", ''.join(map(str,rims[i])), "covers",
              sum(bool(b & (1<<i)) for b in rows.values()), "geometries")
    print("Coverage multiplicities of selected palette:",
          sorted(Counter((selection & b).bit_count() for b in rows.values()).items()))
```
