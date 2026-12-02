```python
from itertools import product
from functools import reduce
from operator import xor
import numpy as np
from sympy import Matrix

# The 24 exceptional size-16 pair profiles from turn 1, in the same order.
profiles = [
    ((0,1,2,3,5,6),(1,1,1,1,3,9)),
    ((0,1,2,3,5,6),(1,1,1,2,2,9)),
    ((0,1,2,5,6),(1,1,1,4,9)),
    ((0,1,2,5,7),(1,1,1,4,9)),
    ((0,1,2,5,6),(1,1,2,3,9)),
    ((0,1,2,5,7),(1,1,2,3,9)),
    ((0,1,2,5,6),(1,1,2,9,3)),
    ((0,1,2,5,7),(1,1,2,9,3)),
    ((0,1,2,5,7),(1,1,3,9,2)),
    ((0,1,2,5,6),(1,2,1,3,9)),
    ((0,1,2,5,7),(1,2,1,3,9)),
    ((0,1,2,5,6),(1,2,2,9,2)),
    ((0,1,5,6),(1,2,4,9)),
    ((0,1,5,7),(1,2,4,9)),
    ((0,1,5,6),(1,2,9,4)),
    ((0,1,5,7),(1,2,9,4)),
    ((0,1,5,6),(1,3,3,9)),
    ((0,1,5,7),(1,3,3,9)),
    ((0,1,5,6),(1,3,9,3)),
    ((0,1,5,7),(1,3,9,3)),
    ((0,1,5,6),(2,2,3,9)),
    ((0,1,5,7),(2,2,3,9)),
    ((0,1,5,7),(1,3,2,9)),
    ((0,1,5),(3,4,9)),
]
def add(x,y):
    return 5*((x//5+y//5)%5)+(x%5+y%5)%5
def neg(x):
    return 5*((-x//5 if x%5==0 else -(x//5))%5)+(-x%5)%5

neg = [5*((-(x//5))%5)+(-(x%5))%5 for x in range(25)]
assert all(add(x,neg[x])==0 for x in range(25))

def layers(P):
    S = [{0}] + [set() for _ in range(10)]
    for p in P:
        for k in range(10,0,-1):
            S[k].update(add(z,p) for z in S[k-1])
    return S

# Translate the missing binary label to 0; all seven singleton labels now equal 1,...,7.
subsets = [tuple(i for i in range(7) if m>>i&1) for m in range(128)]
bx = lambda J: reduce(xor,(i+1 for i in J),0)
quads = [J for J in subsets if len(J)==4 and bx(J)==0]
odd = [J for J in subsets if len(J)%2]
def incidence(Js):
    return np.array([[int(i in J) for i in range(7)] for J in Js],dtype=np.int16)
A = Matrix(incidence(quads).tolist())
print("quadruples (labels)",[tuple(i+1 for i in J) for J in quads],"det",A.det())
Ai = np.array(A.inv_mod(5).tolist(),dtype=np.int16)
assert np.array_equal((incidence(quads)@Ai)%5,np.eye(7,dtype=int))
# A singleton assignment is -A^{-1}h, where h ranges over ordered seven-tuples of holes.
coef = (-incidence(odd)@Ai)%5
groups = [np.array([j for j,J in enumerate(odd) if bx(J)==b]) for b in range(8)]
kodd = np.array([(19-len(J))//2 for J in odd])

def endpoint_table(P,p):
    Q = P.copy()
    Q.remove(p)                    # This particular pair cannot also be used complete.
    S = layers(Q)
    M = np.zeros((10,25),dtype=np.uint32)
    for k in set(kodd):
        for u in range(25):
            allowed = {a for a in range(25) if neg[add(u,a)] not in S[k]}
            M[k,u] = sum(1<<a for a in allowed if add(p,neg[a]) in allowed)
    return M

total = passed = 0
for idx,(support,counts) in enumerate(profiles,1):
    P = [p for p,c in zip(support,counts) for _ in range(c)]
    S = layers(P)
    assert len(P)==16 and 0 not in S[10]
    holes = np.array(sorted(set(range(25))-S[8]),dtype=np.int16)
    h = len(holes)
    assert h in (1,2,5)
    order = sorted(support,key=P.count,reverse=True)
    tables = [endpoint_table(P,p) for p in order]
    survivors = np.zeros(len(order),dtype=np.int64)
    examples = []
    for lo in range(0,h**7,4096):
        ids = np.arange(lo,min(lo+4096,h**7))
        H = holes[(ids[:,None]//(h**np.arange(7)))%h]
        U = 5*(((H//5)@coef.T)%5)+(((H%5)@coef.T)%5)
        for t,M in enumerate(tables):
            ok = np.zeros(len(U),dtype=bool)
            for js in groups:
                masks = M[kodd[js],U[:,js]]
                ok |= np.bitwise_and.reduce(masks,axis=1)!=0
            ids,U = ids[ok],U[ok]
            survivors[t] += len(ids)
            if not len(ids):
                break
        if len(ids) and len(examples)<3:
            examples.extend(ids[:3-len(examples)].tolist())
    print("profile",idx,"holes",holes.tolist(),"assignments",h**7,
          "pair order",order,"passing successive pairs",survivors.tolist(),
          "sample surviving hole-tuple IDs",examples,flush=True)
    total += h**7
    passed += int(survivors[-1])
print("TOTAL singleton assignments",total,"pass all pair types",passed)

# Independent indexed DP on sharpness examples, in the invariant-factor basis C2 x C10 x C10.
def indexed(seq,M):
    d = np.zeros((M+1,2,10,10),dtype=np.int64)
    d[0,0,0,0] = 1
    for i,g in enumerate(seq):
        for k in range(min(i+1,M),0,-1):
            d[k] += np.roll(d[k-1],g,axis=(0,1,2))
    return int(d[M,0,0,0])
Z = [(0,0,0)]
T = [(1,0,0)]+[(0,1,0)]*9+[(0,0,1)]*9
for a in (19,20):
    print("sharpness: length",a+len(T),"N20",indexed(Z*a+T,20))
print("k=1 strictness: length 29 N10",indexed(Z*9+T+[(1,1,1)],10))
```
