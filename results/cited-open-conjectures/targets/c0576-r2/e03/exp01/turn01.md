```python
from itertools import combinations
from collections import Counter
import importlib.util

E = frozenset(range(2, 12))
T = frozenset(range(2, 8))
K, J = frozenset((8, 9)), frozenset((2, 8, 10))
def span(S):
    U = {0}
    for x in S:
        U |= {y ^ x for y in U}
    return frozenset(U)
def rank(S):
    return len(span(S)).bit_length() - 1
def flats(k):
    return sorted({span(s) & E for s in combinations(E,k) if rank(s)==k},key=lambda f:tuple(sorted(f)))
def tau(F):
    return frozenset(x ^ int(bool(x & 4)) for x in F)
def orbits(fs):
    return [tuple(sorted({f,tau(f)},key=lambda q:tuple(sorted(q)))) for f in fs if tuple(sorted(f))<=tuple(sorted(tau(f)))]
def tag(F):
    return ".".join(map(str,sorted(F)))
L,H = flats(2),flats(3)
I = [l for l in L if l<=T]
visible = lambda k:[tag(i) for i in I if rank(k|i)==3]
print("rank counts", [len(flats(k)) for k in range(5)])
print("central and planes over them:")
for u in orbits(I):
    i=u[0]
    print([tag(q) for q in u], [(tag(p-T),int(K<=p),int(J<=p)) for p in H if i<p and p!=T])
print("exterior lines: orbit, visible central lines, k_L")
for u in orbits([l for l in L if not l<=T]):
    l=u[0]
    print([tag(q) for q in u], visible(l),sum(l<p for p in H))
print("planes not over a central line:",[list(map(tag,u)) for u in orbits([p for p in H if rank(p&T)<2])])
print("solvers", {n:importlib.util.find_spec(n)!=None for n in ('pysat','pypblib','z3','ortools','scipy')})
if importlib.util.find_spec('pysat'):
    from pysat.solvers import Solver
    for s in ('g4','cadical195','m22'):
        try:
            with Solver(name=s) as sl:
                print(s,sl.solve())
        except Exception as e:
            print(s,type(e).__name__)
```
