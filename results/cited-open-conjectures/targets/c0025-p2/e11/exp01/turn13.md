```python
from fractions import Fraction
from math import gcd
from sympy.combinatorics import Permutation, PermutationGroup

a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
S=G.order()
assert S==44352000
I=bytes(range(100))
def tab(x):
    return x.ljust(256,b'\0')
def inverse(x):
    y=bytearray(100)
    for i,j in enumerate(x):
        y[j]=i
    return bytes(y)
def mul(x,y):
    return x.translate(tab(y))
def power(x,k):
    r=I
    while k:
        if k&1:
            r=mul(r,x)
        x=mul(x,x)
        k//=2
    return r
def conjugator(x):
    xi,xt=inverse(x),tab(x)
    return lambda v: xi.translate(tab(v)).translate(xt)

# Certified HS cyclic representatives from turn 12.
rows=[(1,44352000,0,0),(6,72,3238562,1),(3,720,3238562,2),
      (2,2880,3238562,3),(8,64,25486313,1),(4,512,25486313,2),
      (2,7680,21024462,10),(20,80,21024462,1),(10,80,21024462,2),
      (5,2000,21024462,4),(4,7680,21024462,5),(7,42,25177905,1),
      (8,64,23180318,1),(4,128,23180318,2),(10,80,16378109,1),
      (5,1200,12276101,3),(8,64,37078581,1),(5,100,35656519,1),
      (15,120,12276101,1),(11,55,24238828,1),(12,48,23099679,1),
      (6,48,23099679,2)]
reps=[power(bytes(G.coset_unrank(r).array_form),k) for m,N,r,k in rows]
weights=[S//N*sum(gcd(k,m)==1 for k in range(1,m+1)) for m,N,_,_ in rows]
assert sum(weights)==S
assert all(power(u,m)==I and all(power(u,k)!=I for k in range(1,m) if not m%k)
           for u,(m,N,r,j) in zip(reps,rows))

# Use an actual 7-element and enumerate every possible involution that
# could be a star transposition in S8 or a nonidentity square in 4^3.
x=reps[11]
cg=[conjugator(bytes(g)) for g in (a,b)]
invs=[reps[3],reps[6]]
ix={v:i for i,v in enumerate(invs)}
gm=[[],[]]
for t in invs:
    for m,c in zip(gm,cg):
        v=c(t)
        if v not in ix:
            ix[v]=len(invs)
            invs.append(v)
        m.append(ix[v])
assert len(invs)==S//2880+S//7680
def on_involutions(u):
    c=conjugator(u)
    return [ix[c(v)] for v in invs]
xm=on_involutions(x)
tested=set()
elementary=set()
stars=set()
for i,t in enumerate(invs):
    if i in tested:
        continue
    orbit=[i]
    j=xm[i]
    while j!=i:
        orbit.append(j)
        j=xm[j]
    tested.update(orbit)
    if len(orbit)!=7:
        continue
    line=frozenset(orbit)
    products=[mul(t,invs[j]) for j in orbit[1:]]
    if all(v in ix and ix[v] in line for v in products):
        # x permutes all seven nonidentity involutions, so testing
        # products with t already implies closure under all products.
        elementary.add(line)
    if not all(v!=I and power(v,3)==I for v in products):
        continue
    if any(power(mul(power(x,k),t),8)!=I for k in (1,2,3)):
        continue
    # In S8 the transpositions form one conjugacy orbit of length 28.
    c=conjugator(t)
    tr=[i]
    seen={i}
    for v in tr:
        for j in (xm[v],ix[c(invs[v])]):
            if j not in seen:
                seen.add(j)
                tr.append(j)
        if len(tr)>28:
            break
    if len(tr)!=28:
        continue
    H=PermutationGroup(Permutation(list(x)),Permutation(list(t)))
    if H.order()==40320:
        stars.add(frozenset(tr))
assert len(tested)==len(invs)
print("Over a fixed order-7 subgroup: S8 transposition sets",len(stars),
      "normalized elementary 2^3 sets",len(elementary),flush=True)

rep_maps=[on_involutions(u) for u in reps]
def image(A,p):
    return frozenset(p[i] for i in A)
def investigate(label,candidates,degree):
    left=set(candidates)
    hits=0
    while left:
        A=min(left,key=lambda B:sorted(B))
        orb=[A]
        seen={A}
        for B in orb:
            for g in gm:
                C=image(B,g)
                if C not in seen:
                    seen.add(C)
                    orb.append(C)
            if len(orb)>degree:
                break
        if len(orb)>degree:
            left.discard(A)
            continue
        left.difference_update(seen)
        if len(orb)!=degree:
            continue
        hits+=1
        fix=[sum(image(B,p)==B for B in orb) for p in rep_maps]
        assert fix[0]==degree and sum(w*f for w,f in zip(weights,fix))==S
        omitted=[i for i,f in enumerate(fix) if not f]
        D=sum(weights[i] for i in omitted)
        print(label,"index",degree,"H order",S//degree,"fixed cosets",fix,
              "omitted (class ID,order,N)",[(i+1,*rows[i][:2]) for i in omitted],
              "D",D,"delta",Fraction(D,S),"margin",325*D-89*S,flush=True)
    return hits
assert investigate("HS/stabilizer of S8 transpositions",stars,1100)>=1
assert investigate("HS/N(2^3), index 4125",elementary,4125)>=1
```
