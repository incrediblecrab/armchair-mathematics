```python
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from random import Random
import networkx as nx
from sympy.combinatorics import Permutation, PermutationGroup

a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
HS=PermutationGroup(Permutation(a),Permutation(b))
H0=HS.stabilizer(99)
assert H0.order()==443520 and set(range(22)) in H0.orbits()
M22=PermutationGroup([Permutation(p.array_form[:22]) for p in H0.generators])
assert M22.order()==443520
M11=PermutationGroup(Permutation(list(range(1,11))+[0]),
                     Permutation([[2,6,10,7],[3,9,4,5]],size=11))
assert M11.order()==7920

def phi(m):
    return sum(gcd(k,m)==1 for k in range(1,m+1))

# Return one generator of each cyclic class, its order, and its normalizer.
def cyclic(H):
    n,S=H.degree,H.order()
    rng=Random(22409)
    gs=[]
    while not gs or PermutationGroup(gs).order()!=S:
        gs.append(H.coset_unrank(rng.randrange(S)))
    conj=[(bytes((g**-1).array_form),bytes(g.array_form).ljust(256,b'\0')) for g in gs]
    seen,rows=set(),[]
    def add(x):
        if x in seen:
            return
        powers=[bytes(range(n))]
        tr=x.ljust(256,b'\0')
        y=x
        while y!=powers[0]:
            powers.append(y)
            y=y.translate(tr)
        m=len(powers)
        orbit=[powers[k%m] for k in range(1,m+1) if gcd(k,m)==1]
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        for y in orbit:
            tr=y.ljust(256,b'\0')
            for left,right in conj:
                z=left.translate(tr).translate(right)
                if z not in seen:
                    seen.add(z)
                    orbit.append(z)
        N,r=divmod(S*phi(m),len(orbit))
        assert not r and not S%N
        rows.append((x,m,N))
    add(bytes(range(n)))
    for _ in range(1000):
        if len(seen)==S:
            break
        p=H.coset_unrank(rng.randrange(S))
        m=int(p.order())
        for k in range(1,m):
            if m%k==0:
                add(bytes((p**k).array_form))
    if len(seen)!=S:
        for p in H.generate_schreier_sims(af=True):
            add(bytes(p))
            if len(seen)==S:
                break
    assert len(seen)==S==sum(S//N*phi(m) for _,m,N in rows)
    return rows

# In the degree-275 McL model, (order, number of fixed vertices) separates
# every cyclic class. The centralizer is included for the involution action.
mc=[(1,275,898128000,898128000),(2,35,40320,40320),(3,5,29160,58320),
    (3,14,972,1944),(4,7,96,192),(5,5,25,100),(5,0,750,3000),
    (6,5,360,720),(6,2,36,72),(7,2,14,42),(8,1,8,32),(9,2,27,81),
    (10,0,30,120),(11,0,11,55),(12,1,12,48),(14,0,14,42),
    (15,0,30,120),(30,0,30,120)]
hs=[(1,100,44352000),(6,0,72),(3,10,720),(2,0,2880),(8,2,64),
    (4,8,512),(2,20,7680),(20,0,80),(10,0,80),(5,0,2000),
    (4,0,7680),(7,2,42),(8,0,64),(4,4,128),(10,0,80),(5,0,1200),
    (8,0,64),(5,5,100),(15,0,120),(11,1,55),(12,0,48),(6,2,48)]
sm,sh=898128000,44352000
assert len({(m,f) for m,f,_,_ in mc})==len(mc)
for S,table in [(sm,mc),(sh,hs)]:
    weights=[S//r[-1]*phi(r[0]) for r in table]
    assert sum(weights)==sum(w*r[1] for w,r in zip(weights,table))==S

def exact(label,S,missing):
    d=sum(S//r[-1]*phi(r[0]) for r in missing)
    print(label,"omitted (order, natural fixed points, normalizer)",
          [(r[0],r[1],r[-1]) for r in missing],"D",d,
          "delta",Fraction(d,S),"margin",325*d-89*S,flush=True)

exact("McL/U4(3)",sm,[r for r in mc if not r[1]])
exact("McL/2.A8",sm,[r for r in mc if r[2]%2])
exact("HS/M22",sh,[r for r in hs if not r[1]])

# Embed this M22 in McL by fixing the distinguished point of the Witt
# design on 23 points, acting on 22 points plus its 253 heptads.
poly=sum(1<<i for i in (0,1,5,6,7,9,11))
words=[0]
for j in range(12):
    words += [x^(poly<<j) for x in words]
blocks={x for x in words if x.bit_count()==7}
assert len(blocks)==253
def fixed275(x):
    p=list(x)+[22]
    def image(B):
        return sum(1<<p[j] for j in range(23) if B>>j&1)
    images=[(B,image(B)) for B in blocks]
    assert all(C in blocks for B,C in images)
    return sum(i==j for i,j in enumerate(x))+sum(B==C for B,C in images)

for name,H in [("M22",M22),("M11",M11)]:
    rows=cyclic(H)
    print(name,"cyclic (order,N)",sorted((m,N) for _,m,N in rows),flush=True)
    if name=="M22":
        reached={(m,fixed275(x)) for x,m,N in rows}
        assert reached<={(m,f) for m,f,_,_ in mc}
        assert all(next(ng for a,b,_,ng in mc if (a,b)==(m,fixed275(x)))%nh==0
                   for x,m,nh in rows)
        exact("McL/embedded M22",sm,[r for r in mc if r[:2] not in reached])
    for group,S,table in [("McL",sm,mc),("HS",sh,hs)]:
        B=nx.Graph()
        for i,(_,m,nh) in enumerate(rows):
            for j,r in enumerate(table):
                if r[0]==m and r[-1]%nh==0:
                    B.add_edge((0,i),(1,j),weight=S//r[-1]*phi(m))
        match=nx.max_weight_matching(B)
        d=S-sum(B[x][y]["weight"] for x,y in match)
        print(group,"/ any",name,"relaxed matching D >=",d,"delta >=",Fraction(d,S),
              "margin >=",325*d-89*S,flush=True)
```
