```python
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd, lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

def shape(p):
    seen = set()
    lengths = []
    for i in range(len(p)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = p[j], k+1
            lengths.append(k)
    return tuple(sorted(Counter(lengths).items()))

def order(p):
    return lcm(*(k for k,_ in shape(p)))

def phi(m):
    return sum(gcd(k,m)==1 for k in range(1,m+1))

# A normal 2-group cannot change the odd part of an element's order
# on passing to the quotient. This screens both 2^4:A7 stabilizers
# without choosing either embedding in McL.
a7 = {order(p) for p in permutations(range(7))
      if (7-sum(v for _,v in shape(p)))%2==0}
def oddpart(m):
    return m // (m & -m)
mcl = [(1,898128000),(2,40320),(3,58320),(3,1944),(4,192),(5,100),
       (5,3000),(6,720),(6,72),(7,42),(8,32),(9,81),(10,120),(11,55),
       (12,48),(14,42),(15,120),(30,120)]
def lower(table, omitted):
    return sum((Fraction(phi(m),N) for m,N in table if m in omitted), Fraction())
missing = sorted({m for m,N in mcl if oddpart(m) not in {oddpart(k) for k in a7}})
print("A7 spectrum",sorted(a7),"McL/2^4:A7 forced omitted orders",missing,
      "lower bound",lower(mcl,missing),flush=True)

# Independently recover the near-minimal HS action by finding its
# point stabilizer inside the previously constructed HS, not just
# a model of its abstract isomorphism type.
a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
S=G.order()
assert S==44352000
rng=Random(22408)
def sample(m):
    while True:
        r=rng.randrange(S)
        p=G.coset_unrank(r)
        if order(p.array_form)==m:
            return r,p

r,p=sample(20)
allowed={1,2,3,4,5,6,7,8,10,12,20}
for trial in range(6000):
    s,q=sample(7)
    if any(order(w.array_form) not in allowed for w in
           (p*q,p**-1*q,p*q**2,p**2*q,p*q*p*q**2,p**3*q**3)):
        continue
    H=PermutationGroup(p,q)
    if H.order()==252000:
        break
else:
    raise RuntimeError("no index-176 subgroup generated")
print("HS embedded H generator unrank indices",r,s,"H order",H.order(),
      "orbits",sorted(map(len,H.orbits())),flush=True)

# For each parent cyclic class, use a representative and directly test
# fixed cosets. A full-size subset orbit gives an equivalent shortcut.
def image(B,p):
    return frozenset(p[i] for i in B)
for B in sorted(H.orbits(),key=len):
    B=frozenset(B)
    orbit=[B]
    seen={B}
    for A in orbit:
        for g in (a,b):
            C=image(A,g)
            if C not in seen:
                seen.add(C)
                orbit.append(C)
    if len(orbit)==176:
        break
else:
    orbit=None

if orbit is None:
    transversal=G.coset_transversal(H)
    assert len(transversal)==176
def fix(x):
    if orbit is not None:
        return sum(image(A,x)==A for A in orbit)
    p=Permutation(list(x))
    return sum(H.contains(t*p*t**-1) for t in transversal)

# Distinguish parent cyclic classes by their 100-point cycle shapes.
# Only two shapes are ambiguous: the fixed-point-free 5 and two of
# the 8 classes. For those, use exact transporter counts in HS.
rows=[
    (1,44352000,((1,100),)),(6,72,((2,5),(6,15))),
    (3,720,((1,10),(3,30))),(2,2880,((2,50),)),
    (8,64,((1,2),(2,3),(4,3),(8,10))),(4,512,((1,8),(2,6),(4,20))),
    (2,7680,((1,20),(2,40))),(20,80,((10,2),(20,4))),
    (10,80,((5,4),(10,8))),(5,2000,((5,20),)),(4,7680,((2,10),(4,20))),
    (7,42,((1,2),(7,14))),(8,64,((2,2),(4,4),(8,10))),
    (4,128,((1,4),(2,8),(4,20))),(10,80,((10,10),)),
    (5,1200,((5,20),)),(8,64,((2,2),(4,4),(8,10))),
    (5,100,((1,5),(5,19))),(15,120,((5,2),(15,6))),
    (11,55,((1,1),(11,9))),(12,48,((2,1),(4,2),(6,3),(12,6))),
    (6,48,((1,2),(2,4),(3,6),(6,12)))]
assert sum(S//N*phi(m) for m,N,_ in rows)==S
byshape={}
for i,(_,_,sh) in enumerate(rows):
    byshape.setdefault(sh,[]).append(i)

# A distinct fixed-coset count proves nonconjugacy of cyclic groups.
# If counts agree for the ambiguous 8s, distinguish by exhaustive
# transporter in a stabilizer chain.
def conjugate_cyclic(x,y):
    cycle=max(x.cyclic_form,key=len)
    base,sg=G.schreier_sims_incremental(base=cycle[:7])
    pad=bytes(range(100,256))
    I=bytes(range(256))
    X=bytes(x.array_form)+pad
    gs=[bytes(g.array_form)+pad for g in sg]
    prev={v:c[j-1] for c in x.cyclic_form for j,v in enumerate(c)}
    lens={v:len(c) for c in x.cyclic_form for v in c}
    fixed,layers=set(),[]
    for v in base:
        tr={v:I}
        queue=[v]
        for u in queue:
            for g in gs:
                z=g[u]
                if z not in tr:
                    tr[z]=tr[u].translate(g)
                    queue.append(z)
        layers.append((v,prev.get(v) if prev.get(v) in fixed else None,
                       lens.get(v,1),tr))
        fixed.add(v)
        gs=[g for g in gs if g[v]==v]
    lens_y={v:len(c) for c in y.cyclic_form for v in c}
    for k in range(1,int(y.order())):
        if gcd(k,int(y.order()))!=1:
            continue
        Y=bytes((y**k).array_form)+pad
        def search(i,R):
            if i==len(layers):
                return X.translate(R)==R.translate(Y)
            v,prev,length,tr=layers[i]
            return any(search(i+1,t.translate(R)) for z,t in tr.items()
                       if (R[z]==Y[R[prev]] if prev is not None else
                           lens_y.get(R[z],1)==length))
        if search(0,I):
            return True
    return False

reps={0:G.identity}
fixed={0:176}
for step in range(3000):
    if len(reps)==len(rows):
        break
    u=G.coset_unrank(rng.randrange(S))
    m=order(u.array_form)
    for k in range(1,m):
        if m%k:
            continue
        x=u**k
        sh=shape(x.array_form)
        ids=byshape[sh]
        if all(i in reps for i in ids):
            continue
        if len(ids)==1:
            i=ids[0]
        elif rows[ids[0]][0]==5:
            C=G.centralizer(x).order()
            assert 4*C in {1200,2000}
            i=next(i for i in ids if rows[i][1]==4*C)
        else:
            f=fix(x.array_form)
            if any(fixed[j]==f and conjugate_cyclic(reps[j],x) for j in ids if j in reps):
                continue
            i=next(j for j in ids if j not in reps)
        if i not in reps:
            reps[i]=x
            fixed[i]=fix(x.array_form)
assert len(reps)==len(rows)
mass=[S//N*phi(m) for m,N,sh in rows]
assert sum(mass[i]*fixed[i] for i in reps)==S
omit=[i for i in reps if fixed[i]==0]
d=sum(mass[i] for i in omit)
print("HS/176 omitted (order,N,100-point cycles):",
      [rows[i] for i in sorted(omit)])
print("HS/176 D",d,"delta",Fraction(d,S),"325D-89|HS|",325*d-89*S)
```
