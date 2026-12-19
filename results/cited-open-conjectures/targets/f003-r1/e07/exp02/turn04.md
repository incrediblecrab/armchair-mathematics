```python
from itertools import permutations, product
from math import factorial, gcd, lcm, prod
from collections import Counter
import numpy as np
from sympy import factorint
from sympy.combinatorics import Permutation, PermutationGroup

# Verify the local input to the cube-fiber test without a quandle catalogue.
D = range(4)
options = [[p for p in permutations(D) if all((p[i] == i) == (i == j) for i in D)]
           for j in D]
local = Counter()
for S in product(*options):
    if any(len({s[i] for s in S}) != 4 for i in D):
        continue
    if not all(S[k][S[j][i]] == S[S[k][j]][S[k][i]] for i,j,k in product(D, repeat=3)):
        continue
    K = PermutationGroup([Permutation(list(s)) for s in S])
    local[tuple(sorted(int(g.order()) for g in K.generators)), int(K.order()),
          len(K.orbit(0))] += 1
print("Labelled latin 4-tables (translation orders, inner order, orbit size):",
      dict(local), flush=True)

# Audit the abstract socles: order formulas from the finite simple group list.
# q >= 161 already exceeds the bound for PSL2, the smallest unbounded family in q.
# Higher classical ranks than the loops below exceed the bound by their
# unipotent subgroup alone. Count exceptional low-rank isomorphisms only once.
cap = 2_000_000
inventory = {}
def add(name, size):
    if size <= cap:
        if name in inventory:
            assert inventory[name] == size
        inventory[name] = size

for n in range(5,12):
    name = {5:"L2(5)",6:"L2(9)"}.get(n, f"A{n}")
    add(name, factorial(n)//2)

for q in range(2,161):
    f = factorint(q)
    if len(f) != 1:
        continue
    for n in range(2,9):
        for unit in (False,True):
            if (n == 2 and (unit or q < 4)) or (unit and n == 3 and q == 2):
                continue
            t = -1 if unit else 1
            order = (q**(n*(n-1)//2)*prod(q**i-t**i for i in range(2,n+1))
                     //gcd(n,q-t))
            name = f"{'U' if unit else 'L'}{n}({q})"
            name = {"L2(4)":"L2(5)", "L3(2)":"L2(7)", "L4(2)":"A8",
                    "U4(2)":"PSp4(3)"}.get(name,name)
            add(name,order)
    for r in range(2,6):
        order = q**(r*r)*prod(q**(2*i)-1 for i in range(1,r+1))//gcd(2,q-1)
        if (r,q) != (2,2):
            add(f"PSp{2*r}({q})",order)
        if r >= 3 and q%2:
            add(f"Omega{2*r+1}({q})",order)
    for r in (4,5):
        for t in (1,-1):
            order = (q**(r*(r-1))*(q**r-t)*prod(q**(2*i)-1 for i in range(1,r))
                     //gcd(4,q**r-t))
            add(f"POmega{2*r}({q},{t})",order)
    if q >= 3:
        add(f"G2({q})",q**6*(q**6-1)*(q*q-1))
    p,e = next(iter(f.items()))
    if p == 2 and e >= 3 and e%2:
        add(f"Sz({q})",q*q*(q*q+1)*(q-1))
    if p == 3 and e >= 3 and e%2:
        add(f"Ree({q})",q**3*(q**3+1)*(q-1))
# The small derived exceptions are aliases or exceed the bound:
# Sp4(2)'=A6, G2(2)'=U3(3), Ree(3)'=L2(8), Tits group order 17971200.
# The other exceptional families all start above the bound.
for name,size in [("M11",7920),("M12",95040),("M22",443520),("J1",175560),
                  ("J2",604800)]:
    add(name,size)
remaining = sorted(k for k in inventory if not k.startswith("L2(") and k != "J2")
print("Abstract simple socles:",len(inventory),"excluded L2 types:",
      sum(k.startswith("L2(") for k in inventory),"excluded J2: 1",
      "remaining:",remaining,flush=True)
assert set(remaining) == set("""
A7 A8 A9 A10 L3(3) L3(4) L3(5) L3(7) U3(3) U3(4) U3(5)
PSp4(3) PSp4(4) PSp6(2) M11 M12 M22 J1 Sz(8)
""".split())

# Independent direct conjugation-row check on the three near-miss socles.
def roots(unitary):
    if unitary:
        q,dim = 9,3
        add = lambda x,y: (x%3+y%3)%3 + 3*((x//3+y//3)%3)
        mul = lambda x,y: ((x%3)*(y%3)-(x//3)*(y//3))%3 + 3*(((x%3)*(y//3)+(x//3)*(y%3))%3)
        bar = lambda x: x%3+3*((-(x//3))%3)
    else:
        q,dim = 3,4
        add = lambda x,y: (x+y)%3
        mul = lambda x,y: (x*y)%3
    I = {a:next(b for b in range(1,q) if mul(a,b)==1) for a in range(1,q)}
    def dot(v,w):
        t = 0
        for a,b in zip(v,w):
            t = add(t,mul(a,b))
        return t
    def dual(v):
        if unitary:
            return tuple(map(bar,v))
        return tuple((-x)%3 for x in v[2:])+v[:2]
    pts = [(0,)*i+(1,)+w for i in range(dim) for w in product(range(q),repeat=dim-i-1)]
    pts = [v for v in pts if dot(v,dual(v))==0]
    ids = {v:i for i,v in enumerate(pts)}
    out = []
    for v in pts:
        g = []
        for w in pts:
            k = mul(3 if unitary else 1,dot(w,dual(v)))
            z = tuple(add(a,mul(k,b)) for a,b in zip(w,v))
            h = I[next(a for a in z if a)]
            g.append(ids[tuple(mul(a,h) for a in z)])
        out.append(Permutation(g))
    return out

def rows(name,candidates,N):
    gs = []
    o = 1
    for g in candidates:
        G = PermutationGroup(gs+[g])
        h = int(G.order())
        if h > o:
            gs.append(g)
            o = h
        if o == N:
            break
    assert o == N
    n = G.degree
    E = np.arange(n,dtype=np.uint8)[None,:]
    for L in reversed(G.basic_transversals):
        E = np.concatenate([np.array(t.array_form,dtype=np.uint8)[E] for t in L.values()])
    ids = {x.tobytes():i for i,x in enumerate(E)}
    assert len(ids)==len(E)==N
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    edges = np.empty((N,len(gs)),dtype=np.int32)
    for j,g in enumerate(gs):
        p = np.array(g.array_form,dtype=np.uint8)
        edges[:,j] = [ids[x.tobytes()] for x in p[E[:,np.argsort(p)]]]
    mat = csr_matrix((np.ones(edges.size,dtype=bool),edges.ravel(),
                      np.arange(0,edges.size+1,len(gs))),shape=(N,N))
    _,lab = connected_components(mat,directed=True,connection="strong")
    sizes = np.bincount(lab)
    results = Counter()
    for a in np.flatnonzero(sizes<=512):
        C = E[lab==a]
        x = C[0]
        o = int(Permutation(x.tolist()).order())
        if o == 3 or o%3:
            continue
        z = x[x[x]]
        d = int(sizes[lab[ids[z.tobytes()]]])
        cube = np.take_along_axis(C,np.take_along_axis(C,C,axis=1),axis=1)
        fiber = np.all(cube==z,axis=1).sum()
        assert len(C)==d*fiber
        row = np.take_along_axis(C,x[np.argsort(C,axis=1)],axis=1)
        assert all(t.tobytes() in ids and lab[ids[t.tobytes()]]==a for t in row)
        distinct = len({v.tobytes() for v in row})
        fixed = np.all(row==x,axis=1).sum()
        results[o,len(C),d,int(fiber),distinct,int(fixed)] += 1
    print(name,"(order, class size, cube class size, fiber, distinct row entries,",
          "columns returning x): multiplicity",dict(sorted(results.items())),flush=True)

from sympy.combinatorics.named_groups import AlternatingGroup
rows("A7",AlternatingGroup(7).generators,2520)
rows("PSU3(3)",roots(True),6048)
rows("PSp4(3)",roots(False),25920)
```
