```python
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

# In HS, omitting 11 and either 7 or 20 already clears the target.
# Exhaust the remaining (cyclic 7, cyclic 20) pairs up to conjugacy.
a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
S=G.order()
assert S==44352000
I=bytes(range(100))
def tab(p):
    return p.ljust(256,b'\0')
def mul(p,q):
    return p.translate(tab(q))
def inverse(p):
    z=bytearray(100)
    for i,j in enumerate(p):
        z[j]=i
    return bytes(z)
def conjugator(p):
    pi,pt=inverse(p),tab(p)
    return lambda v:pi.translate(tab(v)).translate(pt)
def powers(p,m):
    out=[I]
    pt=tab(p)
    for _ in range(m-1):
        out.append(out[-1].translate(pt))
    assert out[-1].translate(pt)==I and len(set(out))==m
    return out

rows=[(1,S,0,0),(6,72,3238562,1),(3,720,3238562,2),(2,2880,3238562,3),
      (8,64,25486313,1),(4,512,25486313,2),(2,7680,21024462,10),
      (20,80,21024462,1),(10,80,21024462,2),(5,2000,21024462,4),(4,7680,21024462,5),
      (7,42,25177905,1),(8,64,23180318,1),(4,128,23180318,2),(10,80,16378109,1),
      (5,1200,12276101,3),(8,64,37078581,1),(5,100,35656519,1),(15,120,12276101,1),
      (11,55,24238828,1),(12,48,23099679,1),(6,48,23099679,2)]
ps=[G.coset_unrank(r)**k for _,_,r,k in rows]
weights=[S//N*sum(gcd(k,m)==1 for k in range(1,m+1)) for m,N,_,_ in rows]
assert sum(weights)==S
for omit in [(7,11),(11,20)]:
    lo=sum(w for w,row in zip(weights,rows) if row[0] in omit)
    print("Absent orders",omit,"delta >=",Fraction(lo,S),"margin >=",325*lo-89*S)

xp=ps[11]
x=bytes(xp.array_form)
X=powers(x,7)
rng=Random(22416)
images={}
for _ in range(30000):
    w=bytes(G.coset_unrank(rng.randrange(S)).array_form)
    cw=conjugator(w)
    key=min(cw(v) for v in X[1:])
    if key in images:
        z=mul(w,inverse(images[key]))
        if conjugator(z)(x) in (X[3],X[5]):
            break
    else:
        images[key]=w
else:
    raise RuntimeError("no generator of the order-7 normalizer found")
assert PermutationGroup(xp,Permutation(list(z))).order()==42
nc=[conjugator(x),conjugator(z)]
del images

def canonical20(y):
    step=tab(mul(y,y))
    odd=[y]
    for _ in range(9):
        odd.append(odd[-1].translate(step))
    return min(odd[i] for i in (0,1,3,4,6,8,9,5))  # exponents 1,3,7,9,13,17,19,11

gc=[conjugator(bytes(g)) for g in (a,b)]
root=canonical20(bytes(ps[7].array_form))
queue=[root]
remaining={root}
for u in queue:
    for c in gc:
        v=canonical20(c(u))
        if v not in remaining:
            remaining.add(v)
            queue.append(v)
assert len(queue)==S//80
del queue
print("Actual cyclic 20-subgroups",len(remaining),flush=True)

def has_order11(w):
    # In the certified HS spectrum only order 11 has an 11-cycle.
    # Such an element has exactly one fixed vertex, so inspect 0 and 1.
    i=0 if w[0]!=0 else 1
    j=w[i]
    for _ in range(10):
        if j==i:
            return False
        j=w[j]
    return j==i

def find11(y):
    Y=powers(y,20)
    for j in (1,3,7,9,11,13,17,19):
        for h in X[1:]:
            if has_order11(mul(h,Y[j])):
                return True
    w=I
    for _ in range(96):
        w=mul(mul(w,X[rng.randrange(1,7)]),Y[rng.randrange(1,20)])
        if has_order11(w):
            return True
    return False

def certify(H):
    transversal=G.coset_transversal(H)
    assert len(transversal)==176
    fix=[sum(H.contains(t*p*~t) for t in transversal) for p in ps]
    assert sum(w*f for w,f in zip(weights,fix))==S
    rank,rem=divmod(sum(w*f*f for w,f in zip(weights,fix)),S)
    assert rem==0 and rank==2 and fix[11]==1
    miss=[i for i,f in enumerate(fix) if not f]
    D=sum(weights[i] for i in miss)
    print("Index-176 H, rank",rank,"fixed cosets of 7",fix[11],
          "omitted (class ID, order, N)",[(i+1,*rows[i][:2]) for i in miss],
          "D",D,"delta",Fraction(D,S),"margin",325*D-89*S,flush=True)

groups=[]
tallies=Counter()
number=0
while remaining:
    u=remaining.pop()
    orb=[u]
    for v in orb:
        for c in nc:
            y=canonical20(c(v))
            if y in remaining:
                remaining.remove(y)
                orb.append(y)
    assert 42%len(orb)==0
    number+=1
    if find11(u):
        tallies["explicit order-11 word"]+=len(orb)
        continue
    up=Permutation(list(u))
    H=PermutationGroup(xp,up)
    h=H.order()
    if h%11==0:
        tallies["11 divides generated order"]+=len(orb)
        continue
    if h==252000:
        for i,K in enumerate(groups):
            if K.contains(up):
                break
        else:
            i=len(groups)
            groups.append(H)
            certify(H)
        tallies["index-176 subgroup "+str(i+1)]+=len(orb)
    else:
        tallies["unresolved generated order "+str(h)]+=len(orb)
assert sum(tallies.values())==S//80
print("Normalizer orbits on cyclic 20-subgroups:",number,
      "pair counts over fixed cyclic 7:",sorted(tallies.items()),
      "distinct index-176 stabilizers:",len(groups))
```
