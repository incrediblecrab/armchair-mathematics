```python
from itertools import combinations
from collections import Counter
I = frozenset(range(1,8))
s = lambda *xs: frozenset(xs)
trip = list(map(frozenset, combinations(sorted(I),3)))
quad = list(map(frozenset, combinations(sorted(I),4)))
a = set(trip)-{s(1,2,7),s(3,4,7)}
b = set(quad)-{s(1,2,3,4),s(1,2,5,6),s(3,4,5,6)}
# After dividing the eighth feature by a, try the constant feature 1.
# G_j has rows indexed by triples T avoiding j with a_T b_{T+j}=1.
rows = {j:sorted([T for T in a if j not in T and T|{j} in b],key=sorted) for j in I}
eq = {(U,T):[(j,U-{j},T) for j in sorted(U-T) if U-{j} in a and T|{j} in b]
      for U in b for T in a}
print("active rows", [len(rows[j]) for j in sorted(I)])
print("terms per unit-RHS equation",dict(sorted(Counter(map(len,eq.values())).items())))
parents = {(j,T):(j,T) for j in I for T in rows[j]}
def root(x):
    while x!=parents[x]:
        parents[x]=parents[parents[x]]
        x=parents[x]
    return x
for terms in eq.values():
    if len(terms)==1:
        j,R,T=terms[0]
        parents[root((j,T))]=root((j,R))
print("unit-vector classes", [len({root((j,T)) for T in rows[j]}) for j in sorted(I)])
print("fully fixed conflicting equations",sum(all(root((j,R))==root((j,T)) for j,R,T in terms) and len(terms)!=1 for terms in eq.values()))
```

