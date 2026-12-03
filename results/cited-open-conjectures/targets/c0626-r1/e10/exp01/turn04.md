```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from math import comb, prod

# Remove two external inputs from the reduction: inverse Kemnitz at 9
# and D_4(C9^2). Only small C3^2 checks and ordinary Davenport remain.
def zero3(c):
    return sum(x//3 for x in c)%3 == sum(x%3 for x in c)%3 == 0

def contains(B,C):
    return not (Counter(C)-Counter(B))

triples = [c for c in combinations_with_replacement(range(9),3) if zero3(c)]
short = [c for k in (1,2,3) for c in combinations_with_replacement(range(9),k) if zero3(c)]
for k,packets in ((7,short),(9,triples)):
    bad = sum(not any(contains(B,c) for c in packets)
              for B in combinations_with_replacement(range(9),k))
    print("C3^2 length",k,"avoiding permitted packets",bad)
    assert bad == 0

ext = {B for B in combinations_with_replacement(range(9),8)
       if not any(contains(B,c) for c in triples)}
assert len(ext)==54
assert all(sorted(Counter(B).values())==[2]*4 for B in ext)
reroutes = 0
for B in ext:
    for a in set(B):
        for b in set(range(9))-{a}:
            C=list(B); C.remove(a); C.append(b)
            assert tuple(sorted(C)) not in ext
            reroutes += 1
print("eight-tag extremizers",len(ext),"single-tag changes excluded",reroutes)

# In a 32-term 9-zero-free sequence, nine disjoint triples mod 3
# are impossible: their nine divided sums give three summing to zero.
# Eight triples are guaranteed. The turn-2 add-back test forces them
# to be constant at old residues, with two spare terms at each site.
# Their eight divided sums are in ext. Swapping any member of a
# constant triple with a spare from its site cannot change its tag.
# Every residue fiber of size >=5 is therefore monochromatic mod 9,
# hence has size <=8. This independently proves the inverse statement.
shapes = {tuple(sorted(2+3*t for t in k)) for k in product(range(9),repeat=4)
          if sum(k)==8}
print("projected inverse profiles before/after swap cap",len(shapes),
      sorted(h for h in shapes if max(h)<=8))
assert [h for h in shapes if max(h)<=8]==[(8,8,8,8)]
# Seven short packets mod 3 can be extracted from 25 terms; among
# their divided sums take a short zero. Thus eta(C9^2)<=25.
# Starting at 44, three packets of size <=9 leave >=17=D(C9^2).
for m,eta in ((3,7),(9,25)):
    start=5*m-1
    assert start-2*m>=eta and start-3*m==2*m-1
    print("four disjoint packets guaranteed at",start,"in C_%d^2"%m)

# Independent indexed-binomial check of every 161-term orbit.
# Instead of repeated modular rolls, sum signed *integer* counts;
# reduce only at the end. Use actual sites mod 9 as uniform lifts.
O,E,U=(0,0),(1,0),(0,1)
def minus(a,b):
    return (a[0]-b[0],a[1]-b[1])
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
def frame(a,b,c,d):
    e,f,v=minus(b,a),minus(c,a),minus(d,a)
    s=pow(det(e,f)%9,-1,9)
    return (s*det(v,f)%9,s*det(e,v)%9)
profiles=((26,26,17,8),(26,17,17,17))
weights={w for h in profiles for w in permutations(h)}
admiss=[j for j in product(range(9),repeat=4) if sum(j)==9]
orbits=Counter()
for d in product(range(9),repeat=2):
    if any((b+t*d[0])%9==(c+t*d[1])%9==0 for a,b,c,t in admiss): continue
    P=(O,E,U,d)
    assert all(det(minus(b,a),minus(c,a))%3 for a,b,c in combinations(P,3))
    for h in weights:
        key=min((frame(*(P[i] for i in p)),tuple(h[i] for i in p))
                for p in permutations(range(4)))
        orbits[key]+=1
print("fourth site | multiplicities | normalized instances | signed identity mod 3 | quad holes mod 3")
for (d,h),size in sorted(orbits.items()):
    C=Counter()
    w=[[(-1)**j*comb(n,j) for j in range(n+1)] for n in h]
    for a,b,c,t in product(*(range(n+1) for n in h)):
        l=(a+b+c+t)%27
        if l not in (0,25): continue
        C[l,(b+t*d[0])%27,(c+t*d[1])%27] += w[0][a]*w[1][b]*w[2][c]*w[3][t]
    assert all((C[l,x,y]-C[l,x%3,y%3])%3==0
               for l in (0,25) for x,y in product(range(27),repeat=2))
    f=C[0,0,0]%3
    H=[(x,y) for x,y in product(range(3),repeat=2) if C[25,-x%27,-y%27]%3==0] if f==1 else []
    if f==1:
        assert len(H)==3 and det(minus(H[1],H[0]),minus(H[2],H[0]))%3==0
        # Rows of the signed inverse incidence matrix sum to 1,
        # so every singleton lies on H. Its odd-label pair lies on 2H.
        doubled={((2*x)%3,(2*y)%3) for x,y in H}
        P3={(x%3,y%3) for x,y in (O,E,U,d)}
        assert len(P3 & doubled)<=2
    print(d,h,size,f,H if f==1 else "-")

# Sharp examples in C2 x C54^2: z zeros and indexed copies of
# independent basis vectors with multiplicities (1,53,53).
def indexed(z,k):
    total=0
    for a,b,c in product(range(2),range(54),range(54)):
        t=k-a-b-c
        if a%2==b%54==c%54==0 and 0<=t<=z:
            total+=comb(z,t)*comb(1,a)*comb(53,b)*comb(53,c)
    return total
for z in (53,54,107,108):
    print("basis example: length",z+107,"N54",indexed(z,54),"N108",indexed(z,108))
```
