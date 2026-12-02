```python
from fractions import Fraction as F
from collections import Counter
from itertools import accumulate
from math import prod

# Symplectic dual polar quotient W(2m-1,2): vertices are Lagrangians,
# adjacent when their intersection has codimension 1. For every m there
# is exactly one admissible parameter, not just one selected for testing.
stats = Counter()
first = None
winning = []
for m in range(4, 41):
    d = 2*m+1
    C = [(1<<j)-1 for j in range(m+1)]
    k = 2*C[m]
    B = [k-2*C[j] for j in range(m)]
    assert C[m]%2 and C[m] == min(k-C[m], B[-1])
    t = C[m]
    diag = [k-B[j]-C[j] for j in range(m)] + [k-C[m]-2*t]
    den = [1, *accumulate(B, lambda u,v:u*v)]
    def minors(z,s):
        p = [1, z-s*diag[0]]
        for j in range(1,m+1):
            p.append((z-s*diag[j])*p[-1]-s*s*B[j-1]*C[j]*p[-2])
        return p
    lo, hi, s = 0,k,1
    for bit in range(1,241):
        z = lo+hi
        s *= 2
        p = minors(z,s)
        if min(p[:-1])>0 and p[-1]==0:
            lo=hi=z
        elif min(p)>0:
            lo,hi=2*lo,z
        else:
            lo,hi=z,2*hi
        if bit%32 and lo!=hi: continue
        p,r = minors(lo,s),minors(hi,s)
        if min(p[:-1])<=0: continue
        low = [F(p[j],s**j*den[j]) for j in range(m+1)]
        high = [F(r[j],s**j*den[j]) for j in range(m+1)]
        rows = []
        for i in range(m+1,d-1):
            I = [(i*i*(1+low[v])-(d-v)**2*(1+high[d-i]),
                  i*i*(1+high[v])-(d-v)**2*(1+low[d-i])) for v in (1,0)]
            signs = tuple(1 if l>0 else -1 if h<0 else 0 if l==h==0 else None for l,h in I)
            rows.append((i,signs,I))
        if any(None in signs for _,signs,_ in rows): continue
        wins = [i for i,signs,_ in rows if signs==(1,1)]
        if wins:
            winning.append(m)
            if first is None:
                I = next(I for i,_,I in rows if i==wins[0])
                first = (m,d,t,wins[0],(F(lo,s),F(hi,s)),
                         [((1000*l).__floor__(),(1000*h).__ceil__()) for l,h in I])
        stats.update(signs for _,signs,_ in rows)
        break
    else:
        raise ArithmeticError(("unresolved",m))
print("Symplectic W(2m-1,2), 4<=m<=40: winning ranks",winning)
print("sign counts", dict(stats))
print("first formal win: m,d,t,i,theta interval,bounds on 1000*D:",first)

# Short-cycle voltage feasibility. Build W(7,2) from its subspaces, fix
# a BFS tree and certify independent short relations eliminating EVERY
# non-tree edge. A predecessor of Y is a neighbor one layer closer to X.
from itertools import combinations

m=4
n=2*m
half=(1<<m)-1
def pairing(x,y):
    return (((x&half)&(y>>m)).bit_count()+((y&half)&(x>>m)).bit_count())&1

# RREF parametrization: pivots are least nonzero bit positions.
spaces=[]
for piv in combinations(range(n),m):
    free=[(i,j) for i in range(m) for j in range(piv[i]+1,n) if j not in piv]
    for mask in range(1<<len(free)):
        b=[1<<j for j in piv]
        for h,(i,j) in enumerate(free):
            if mask>>h&1: b[i]|=1<<j
        if any(pairing(x,y) for x,y in combinations(b,2)): continue
        pts=[0]
        for x in b: pts += [x^y for y in pts]
        spaces.append(pts)
assert len(spaces)==prod(1+(1<<j) for j in range(1,m+1))

# Each hyperplane of a Lagrangian is the kernel of one nonzero functional.
pencils={}
for idx,pts in enumerate(spaces):
    for f in range(1,1<<m):
        H=tuple(sorted(pts[v] for v in range(1<<m) if not ((v&f).bit_count()&1)))
        pencils.setdefault(H,[]).append(idx)
adj=[set() for _ in spaces]
for vs in pencils.values():
    assert len(vs)==3
    for u,v in combinations(vs,2):
        adj[u].add(v); adj[v].add(u)
X=set(spaces[0])
h=[m-(len(X.intersection(V)).bit_length()-1) for V in spaces]
pred=[{u for u in ns if h[u]==h[v]-1} for v,ns in enumerate(adj)]
parent=[min(ps) if ps else None for ps in pred]
eq=Counter()
for v,ns in enumerate(adj):
    assert len(ns)==30
    for u in ns:
        if h[u]==h[v] and u<v:
            # One lateral-edge pivot; other edges descend, and are
            # eliminated first at this height.
            assert pred[v]&pred[u]
            eq["triangle"]+=1
        if u in pred[v] and u!=parent[v]:
            # One non-tree descending-edge pivot; the other top edge
            # belongs to the tree, both remaining edges have lower height.
            assert pred[u]&pred[parent[v]]
            eq["square"]+=1
E=sum(map(len,adj))//2
assert sum(eq.values())==E-len(adj)+1
print("W(7,2): vertices, edges, gauge-fixed variables, independent equations, nullity:",
      len(adj),E,E-len(adj)+1,dict(eq),0)

# The pivot argument extends to W(2m-1,q) over any finite field:
# on the clique through a hyperplane H, H+(X intersect H^perp) is the
# unique closest Lagrangian to X. This supplies every lateral-edge triangle.
# For two distinct predecessors Y,Z of V, the two distinct hyperplanes
# Y intersect V and Z intersect V contain S=X intersect V. Their annihilator
# lines in X/S are distinct (the pairing with V/S is nondegenerate).
# Thus (Y intersect V intersect Z)+(X intersect Y)+(X intersect Z)
# is isotropic of dimension m, adjacent to Y,Z, and two levels below V.
# This supplies every descending-edge square. With tree voltages zero,
# induction on height forces zero on all edges: no connected double with
# fiber distance >4, regardless of how many formal inequalities pass.
```
