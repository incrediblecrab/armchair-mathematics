```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

# Check whether equality in the proposed lower bound can occur in an actual
# selection from a regular (5,10) parent. Start with five base labels per
# class and double each label, reversing base arcs between opposite layers.
V = list(product(range(5), range(5), range(2)))
index = {v: i for i,v in enumerate(V)}
def arc(u,v):
    c,i,s = u
    d,j,t = v
    if c == d:
        return False
    forward = (d-c)%5 in (1,2)
    # In the base orientation make (0,0) a sink by reversing its outgoing arcs.
    if (c,i)==(0,0):
        forward = False
    elif (d,j)==(0,0):
        forward = True
    return forward ^ (s!=t)

assert all(arc(u,v)+arc(v,u)==int(u[0]!=v[0]) for u in V for v in V)
degrees = Counter((sum(arc(u,v) for v in V), sum(arc(v,u) for v in V)) for u in V)
profiles = Counter(tuple(sum(arc(u,v) for v in V if v[0]==d)
                         for d in range(5) if d!=u[0]) for u in V)
assert degrees == {(20,20):50} and profiles == {(5,5,5,5):50}
S = [(c,i,0) for c in range(5) for i in range(3)]
x = [sum(arc(u,v) for v in S)-6 for u in S]
W = (0,1,4,11,25,35,34)
cost = sum(W[abs(t)] for t in x)
assert x[0]==-6 and cost==40
# A different triple selection in this very parent contains a balanced cycle.
cycle = [(c,i,0) for i in (1,2,3) for c in range(5)]
assert len(set(cycle))==15 and all(arc(u,v) for u,v in zip(cycle,cycle[1:]+cycle[:1]))

bound = Fraction(15*550560000, comb(10,3)**4)
frac = 1-bound/40
print("parent (out,in):",dict(degrees),"root profiles:",dict(profiles))
print("non-Hamiltonian selection scores:",x,"cost:",cost,"sink:",S[0])
print("3-balanced cycle on another selection (indices in lexicographic parent order):",
      [index[v] for v in cycle])
print("exact parent mean cost:",bound,"guaranteed Hamiltonian fraction:",frac,
      "selections:",frac*comb(10,3)**5,"out of",comb(10,3)**5)
```
