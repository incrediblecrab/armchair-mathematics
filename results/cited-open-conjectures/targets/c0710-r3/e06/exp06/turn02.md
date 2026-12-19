```python
from itertools import combinations
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd, isqrt
import pickle

W = 56
S = (0,1,11,13,20,29,30,37,45,48,51,52,56)
old6 = (0,1,11,13,30,45)
special4 = (0,3,8,35)
@lru_cache(None)
def canon_diffs(D):
    g = gcd(*D)
    U = (0,) + tuple(x//g for x in D)
    return min(U, tuple(U[-1]-x for x in reversed(U)))
def shape(I):
    return canon_diffs(tuple(x-I[0] for x in I[1:]))
def subs(I,k):
    return {shape(J) for J in combinations(I,k)}

# Witness a five-shape by an actual nonconstant progression, allowing
# translation, rational affine rescaling of the indices, and reversal.
five = set()
six = defaultdict(set)
for q in range(1,8001):
    classes = defaultdict(list)
    for x in range(1,q+1):
        if gcd(x,q)==1:
            classes[x*x%q].append(x)
    for roots in classes.values():
        k = len(roots)
        for j,x0 in enumerate(roots):
            l = j+4
            delta = roots[l%k]+(l//k)*q-x0
            x = x0
            while delta*(2*x+delta)<=W*q:
                offsets = []
                z = j+1
                while True:
                    dx = roots[z%k]+(z//k)*q-x0
                    n,rem = divmod(dx*(2*x+dx),q)
                    assert rem==0
                    if n>W: break
                    offsets.append(n)
                    z+=1
                five.update(canon_diffs(J) for J in combinations(offsets,4))
                for J in combinations(offsets,5):
                    six[(0,)+J].add((x*x,q))
                x+=q

s5 = subs(S,5)
ok5 = five | s5
bad6 = shape(old6)
bad4 = shape(special4)
near = set()
def accept(U):
    return (len(U)==13 and U[-1]-U[0]<=56 and bad4 not in subs(U,4)
            and bad6 not in subs(U,6))
for V in combinations(S,12):
    for j in range(-56+V[-1],V[0]+57):
        if j in V: continue
        U = tuple(sorted(V+(j,)))
        U = tuple(x-U[0] for x in U)
        if accept(U): near.add(U)
bench = tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
for base in (bench,tuple(bench[-1]-i for i in reversed(bench))):
    for j in range(base[-1]-56,57):
        if j in base: continue
        U = tuple(sorted(base+(j,)))
        U = tuple(x-U[0] for x in U)
        if accept(U): near.add(U)
rows=[]
for U in near:
    F=subs(U,5)
    A=U[:6]; d=U[7]; B=tuple(x-d for x in U[7:])
    rows.append((len(F-ok5),len(F-five),U,A,d,B))
rows.sort()
print("witnessed five classes",len(five),"or inherited from S",len(ok5))
print("one-edit sets passing exceptional-four and old-six checks",len(rows))
print("best missing five-class counts and block pairs")
for row in rows[:8]: print(row)

# Also target short blocks that have a rank-one certificate available by
# transport of the reported Jacobian calculation, not just by conjecture.
# Mobius-equivalent branch sets have a unique map on three fixed points.
# Enumerate normalised integer images via reciprocals about a rational pole:
# if (a,b,c) maps to (0,j,L), the fourth through sixth images are forced.
from fractions import Fraction as F
from itertools import permutations
T=old6
images={}
for a,b,c in permutations(T,3):
    K=F(b-c,b-a)
    cross=[K*F(u-a,u-c) for u in T if u not in (a,b,c)]
    for L in range(5,52):
        for j in range(1,L):
            # cross ratio equals (j-L)*v/(j*(v-L)).
            V=[0,j,L]
            for z in cross:
                den=z*j-j+L
                if not den: break
                v=z*j*L/den
                if v.denominator!=1 or not 0<v<L: break
                V.append(int(v))
            if len(V)==6:
                U=tuple(sorted(V))
                images[U]=(a,b,c,j,L)
print("Mobius images of old6 (twists not yet checked):",len(images))
print("short images",[(U,data) for U,data in sorted(images.items()) if U[-1]<=33])
print("near-edit sets with transported outer block",
      [(r[0],r[2],r[3],r[5]) for r in rows if r[3] in images or r[5] in images][:8])
with open("join57_cache_v1.pkl","wb") as f:
    pickle.dump((five,six,rows,images),f)
```
