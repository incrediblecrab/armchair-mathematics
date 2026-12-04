```python
from itertools import product, combinations
from collections import Counter
import networkx as nx

# Finish the one-sector boundary identifications. A V path of length >=3
# is already a cycle of that many one-edge V sectors, with exactly the
# same graph. A one-edge V would have a loop. The exceptional two-edge
# V quotient has two distinct tips if both copies of a triangle are marked.
def masks(N, c):
    return tuple(sum(1 << x for x in {c[u] for u in ns}) for ns in N)

def valid(N, c):
    return all(m.bit_count() >= min(3,len(ns)) for m,ns in zip(masks(N,c),N))

counts = Counter()
for a,b in product(range(4), repeat=2):
    # P,Q,S,X: the seam is S and the axial path before gluing is S-X-S.
    N = [{2,3},{2,3},{0,1,3},{0,1,2}]
    for d in (a,b):
        for p in (0,1):
            if d & (1 << p):
                m = len(N)
                N.append({p,2,3})
                for u in N[m]:
                    N[u].add(m)
    planar,em = nx.check_planarity(nx.Graph({i:list(ns) for i,ns in enumerate(N)}))
    assert planar
    used = set()
    lens = sorted(len(em.traverse_face(u,v,used)) for u in em for v in em[u]
                  if (u,v) not in used)
    assert lens == [3]*(len(lens)-1)+[4]
    # Enumerate original colors without assuming anything about the tips.
    outcomes = []
    for q in (0,1):
        outcomes.append(any(valid(N,(0,q)+tail)
                            for tail in product(range(4),repeat=len(N)-2)))
    counts[tuple(outcomes)] += 1
    assert valid(N, ([0,0,1,2]+[3]*(len(N)-4)) if (a or b) else [0,1,2,3])
print("Single two-edge V quotient, 16 mark patterns; (equal,unequal):",dict(counts))

# The single bare quadrangle simplifies to the path P-S-Q.
assert valid([{2},{2},{0,1}], (0,1,0))
print("Single unfilled sector: path P-S-Q, witness (P,Q,S)=(0,1,0).")

# For an H path of any length the terminals coalesce to S. Color S=0,
# axial vertex j with 1+j%3, each tip with the missing triangle color.
# Verify exact neighborhood thresholds for every local period/mark type.
def pc(i):
    return 1+i%3
def tip(i):
    return 6-pc(i)-pc(i+1)
def good(ns):
    return len(set(ns)) >= min(len(ns),3)
for i,d,e in product(range(3),range(4),range(4)):
    assert good([0,pc(i-1),pc(i+1)]+
                [tip(i-1)]*d.bit_count()+[tip(i)]*e.bit_count())
for i,d in product(range(3),range(4)):
    assert all(good([0,pc(i+j)]+[tip(i)]*d.bit_count()) for j in (0,1))
    assert good([0,pc(i),pc(i+1)])  # a tip
    assert good([pc(i),pc(i+1)]+[tip(i)]*d.bit_count())  # one-edge pole path: S
assert good([pc(0),pc(1),pc(2)])
print("Single H: verified period-three rule for all lengths and arbitrary marks.")
```
