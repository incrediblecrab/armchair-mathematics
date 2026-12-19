```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from random import Random
import networkx as nx
from sympy.combinatorics import Permutation, PermutationGroup

# Parent cyclic classes from turns 3 and 5, as (order, normalizer order).
parents = {
    "McL": [(1,898128000),(2,40320),(3,58320),(3,1944),(4,192),
            (5,100),(5,3000),(6,720),(6,72),(7,42),(8,32),(9,81),
            (10,120),(11,55),(12,48),(14,42),(15,120),(30,120)],
    "HS": [(1,44352000),(2,2880),(2,7680),(3,720),(4,512),(4,7680),
           (4,128),(5,2000),(5,1200),(5,100),(6,72),(6,48),(7,42),
           (8,64),(8,64),(8,64),(10,80),(10,80),(11,55),(12,48),
           (15,120),(20,80)]
}
def phi(m):
    return sum(gcd(k,m)==1 for k in range(1,m+1))

# Compute H-cyclic classes as actual conjugacy orbits of sets of generators.
# Store permutations as 256-byte translation tables for fast composition.
def cyclic(H):
    size, n = H.order(), H.degree
    assert n <= 256
    pad = bytes(range(n,256))
    ident = bytes(range(256))
    def pack(p):
        return bytes(p.array_form)+pad
    gens = [(pack(s**-1),pack(s)) for s in H.generators]
    seen, rows = set(), []
    def add(x):
        if x in seen:
            return
        powers = [ident]
        y = x
        while y != ident:
            powers.append(y)
            y = y.translate(x)
        m = len(powers)
        orbit = [powers[k % m] for k in range(1,m+1) if gcd(k,m)==1]
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        for y in orbit:
            for a,b in gens:
                z = a.translate(y).translate(b)
                if z not in seen:
                    seen.add(z)
                    orbit.append(z)
        mass = len(orbit)
        N,r = divmod(size*phi(m),mass)
        assert not r and not size%N
        rows.append((m,N))
    add(ident)
    rng = Random(22406)
    while len(seen)<size:
        p = H.coset_unrank(rng.randrange(size))
        x = pack(p)
        m = int(p.order())
        for k in range(1,m):
            if m%k == 0:
                add(pack(p**k))
    assert len(seen)==size==sum(size//N*phi(m) for m,N in rows)
    return rows

def screen(name,H,targets):
    h = cyclic(H)
    print(name,"order",H.order(),"cyclic (order,N)",sorted(h),flush=True)
    for group in targets:
        g = parents[group]
        size = g[0][1]
        weights = [size//N*phi(m) for m,N in g]
        assert sum(weights)==size and size%H.order()==0
        # Relax the Co3 constraint: this gives an upper bound on the
        # proposed matching weight even without compatible ambient labels.
        B = nx.Graph()
        for i,(m,nh) in enumerate(h):
            for j,(k,ng) in enumerate(g):
                if m==k and ng%nh==0:
                    B.add_edge(("h",i),("g",j),weight=weights[j])
        match = nx.max_weight_matching(B)
        w = sum(B[u][v]["weight"] for u,v in match)
        d = size-w
        print(group,"/",name,"index",size//H.order(),"relaxed W",Fraction(w,size),
              "D >=",d,"delta >=",Fraction(d,size),"margin >=",325*d-89*size,flush=True)

# F_(p^2) = F_p[i], i^2=-1 for p=5, i^2=i+1 for p=2.
def field(p):
    q = p*p
    add = [[(x%p+y%p)%p+p*((x//p+y//p)%p) for y in range(q)] for x in range(q)]
    mul = []
    for x in range(q):
        a,b = x%p,x//p
        row = []
        for y in range(q):
            c,d = y%p,y//p
            row.append(((a*c+(-1 if p==5 else 1)*b*d)%p)
                       +p*((a*d+b*c+(b*d if p==2 else 0))%p))
        mul.append(row)
    neg = [add[x].index(0) for x in range(q)]
    inv = [None]+[mul[x].index(1) for x in range(1,q)]
    bar = [next(z for z in range(q) if z==x) for x in range(q)]
    for x in range(q):
        z=1
        for _ in range(p):
            z=mul[z][x]
        bar[x]=z
    def norm(v):
        s = inv[next(x for x in v if x)]
        return tuple(mul[s][x] for x in v)
    def mv(M,v):
        return norm(tuple(add[add[mul[a][v[0]]][mul[b][v[1]]]][mul[c][v[2]]]
                          for a,b,c in M))
    points=sorted({norm(v) for v in product(range(q),repeat=3) if any(v)})
    return add,mul,neg,bar,mv,points

add,mul,neg,bar,mv,points = field(5)
P=[(x,y,z) for x,y,z in points if add[add[mul[x][bar[z]]][mul[y][bar[y]]]][mul[z][bar[x]]]==0]
assert len(P)==126
idx={u:j for j,u in enumerate(P)}
def unitperm(M):
    return Permutation([idx[mv(M,v)] for v in P])
ug=[]
for a,b in [(1,2),(5,2),(0,5)]:
    assert add[b][bar[b]]==neg[mul[a][bar[a]]]
    ug.append(unitperm([(1,neg[bar[a]],b),(0,1,a),(0,0,1)]))
ug.append(unitperm([(0,0,1),(0,4,0),(1,0,0)]))
U=PermutationGroup(ug)
sigma=Permutation([idx[tuple(bar[x] for x in v)] for v in P])
U2=PermutationGroup(ug+[sigma])
assert (U.order(),U2.order())==(126000,252000)
screen("PSU3(5)",U,["McL"])
screen("PSU3(5):2",U2,["HS"])

# Handle all three types of involutory outer extension, without assuming
# that the McL and HS subgroups use the same L3(4):2 embedding.
add,mul,neg,bar,mv,P = field(2)
idx={v:i for i,v in enumerate(P)}
assert len(idx)==21
lg=[]
for i,j in [(0,1),(1,2),(2,0)]:
    for t in (1,2):
        M=[[int(a==b) for b in range(3)] for a in range(3)]
        M[i][j]=t
        dual=list(zip(*M))  # characteristic two: M is its own inverse
        lg.append(Permutation([idx[mv(M,v)] for v in P]+[21+idx[mv(dual,v)] for v in P]))
f=[idx[tuple(bar[x] for x in v)] for v in P]
f=Permutation(f+[21+x for x in f])
s=Permutation(list(range(21,42))+list(range(21)))
assert PermutationGroup(lg).order()==20160
for label,outer in [("field",f),("graph",s),("graph-field",s*f)]:
    H=PermutationGroup(lg+[outer])
    assert H.order()==40320
    screen("L3(4):2 "+label,H,["McL","HS"])

from sympy.combinatorics.named_groups import SymmetricGroup
screen("S8",SymmetricGroup(8),["HS"])
```
