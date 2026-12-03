```python
from itertools import combinations, product, permutations
from collections import defaultdict, Counter
import sympy as sp

# Diagonal derivative in slot 7 for the normalized kernel H=1:
# Delta_7 = e3^2 - (e2 - x12 - x34)(e4 - x1234 - x1256 - x3456).
J = range(6)
sets = lambda k: list(map(frozenset, combinations(J,k)))
A,B,C = (frozenset((i,i+1)) for i in (0,2,4))
T = sets(3)
D = set(sets(2)) - {A,B}
F = set(sets(4)) - {A|B,A|C,B|C}
key = lambda s,t: tuple(int(i in s)+int(i in t) for i in J)
poly = Counter(key(s,t) for s in T for t in T)
poly.subtract(key(s,t) for s in D for t in F)
par = list(range(len(T)))
def root(i):
    while par[i]!=i:
        i=par[i]
    return i
for i,j in combinations(range(len(T)),2):
    if len(T[i]&T[j])==2 and poly[key(T[i],T[j])]==2:
        par[root(i)]=root(j)
classes = sorted(set(map(root,range(len(T)))))
cl = {s:classes.index(root(i)) for i,s in enumerate(T)}
n=len(classes)
print("classes:",[[tuple(i+1 for i in sorted(s)) for s in T if cl[s]==c] for c in range(n)])
group=[]
for sw in (False,True):
    for bits in product(range(2),repeat=3):
        g=[2*((1-i//2) if sw and i//2<2 else i//2)+(i%2^bits[i//2]) for i in J]
        group.append({cl[s]:cl[frozenset(g[i] for i in s)] for s in T})
def orbit(c,d):
    return min(tuple(sorted((g[c],g[d]))) for g in group)
orbs=sorted({orbit(c,d) for c in range(n) for d in range(c,n)})
idx={p:i for i,p in enumerate(orbs)}
X=sp.symbols('y:'+str(len(orbs)))
gram=sp.Matrix(n,n,lambda i,j:X[idx[orbit(i,j)]])
lhs=defaultdict(int)
for s in T:
    for t in T:
        lhs[key(s,t)] += gram[cl[s],cl[t]]
eqs=[lhs[k]-poly[k] for k in set(lhs)|set(poly)]
sol=sp.linsolve(eqs,X)
print("orbits:",len(orbs),"solution:",sol)
if sol:
    G=gram.subs(dict(zip(X,next(iter(sol)))))
    print("Gram:",G)
    if not G.free_symbols:
        print("characteristic polynomial:",sp.factor(G.charpoly().as_expr()))
```
