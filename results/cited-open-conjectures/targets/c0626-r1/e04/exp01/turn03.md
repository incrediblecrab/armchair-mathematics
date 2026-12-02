```python
from collections import Counter
from functools import reduce
from operator import xor
from itertools import combinations
import numpy as np
from sympy import Matrix

# Turn 2 omitted one copy of point 0 from profile 23. Recheck all 24.
profiles = [
    ("012356","111139"), ("012356","111229"),
    ("01256","11149"), ("01257","11149"),
    ("01256","11239"), ("01257","11239"),
    ("01256","11293"), ("01257","11293"), ("01257","11392"),
    ("01256","12139"), ("01257","12139"), ("01256","12292"),
    ("0156","1249"), ("0157","1249"), ("0156","1294"), ("0157","1294"),
    ("0156","1339"), ("0157","1339"), ("0156","1393"), ("0157","1393"),
    ("0156","2239"), ("0157","2239"), ("0157","2329"), ("015","349"),
]

def plus(x,y):
    return 5*((x//5+y//5)%5)+(x%5+y%5)%5

neg = [5*((-(x//5))%5)+(-(x%5))%5 for x in range(25)]

def layers(P):
    S = [{0}] + [set() for _ in range(10)]
    for p in P:
        for k in range(10,0,-1):
            S[k].update(plus(z,p) for z in S[k-1])
    return S

labels = range(1,8)
quads = [J for J in combinations(labels,4) if reduce(xor,J)==0]
odd = [J for r in (1,3,5,7) for J in combinations(labels,r)]
def incidence(Js):
    return [[int(i in J) for i in labels] for J in Js]

A = Matrix(incidence(quads))
assert abs(A.det()) == 32
coef = np.array((-Matrix(incidence(odd))*A.inv_mod(5)).tolist(),dtype=np.int16)%5
binary = np.array([reduce(xor,J) for J in odd])
ks = np.array([(19-len(J))//2 for J in odd])
groups = [np.flatnonzero(binary==b) for b in range(8)]

hist = Counter()
assignment_total = first_pass = all_pass = 0
for idx,(sites,mults) in enumerate(profiles,1):
    P = [int(p) for p,m in zip(sites,mults,strict=True) for _ in range(int(m))]
    S = layers(P)
    assert len(P)==16 and 0 not in S[10], (idx,P)
    H = np.array(sorted(set(range(25))-S[8]),dtype=np.int16)
    h = len(H)
    assert h in (1,2,5)
    hist[h] += 1
    order = sorted(set(P),key=lambda p:(-P.count(p),p))
    assert P.count(order[0])==9

    tables = []
    for p in order:
        Q = P.copy()
        Q.remove(p)
        L = layers(Q)
        table = np.zeros((10,25),dtype=np.uint32)
        for k in set(ks):
            for u in range(25):
                safe = {a for a in range(25) if neg[plus(u,a)] not in L[k]}
                table[k,u] = sum(1<<a for a in safe if plus(p,neg[a]) in safe)
        tables.append(table)

    passing = [0]*len(order)
    example_ids = []
    for start in range(0,h**7,4096):
        ids = np.arange(start,min(start+4096,h**7))
        holes = H[(ids[:,None]//(h**np.arange(7)))%h]
        sums = 5*((holes//5 @ coef.T)%5)+((holes%5 @ coef.T)%5)
        for t,table in enumerate(tables):
            ok = np.zeros(len(ids),dtype=bool)
            for J in groups:
                ok |= np.bitwise_and.reduce(table[ks[J],sums[:,J]],axis=1)!=0
            ids,sums = ids[ok],sums[ok]
            passing[t] += len(ids)
            if not len(ids):
                break
        example_ids.extend(ids[:max(0,3-len(example_ids))].tolist())
    assignment_total += h**7
    first_pass += passing[0]
    all_pass += passing[-1]
    print(idx,"holes",H.tolist(),"dominant pair",order[0],"assignments",h**7,
          "pass dominant",passing[0],"pass all",passing[-1],"sample IDs",example_ids,
          flush=True)

print("hole-count histogram",sorted(hist.items()),"assignments",assignment_total,
      "oriented dominant-pair choices tested",200*assignment_total,
      "pass dominant",first_pass,"pass all",all_pass)

# Indexed counts in C2 x C10 x C10, treating each copy as a separate term.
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
    print("Z^%d T: length"%a,a+len(T),"N20",indexed(Z*a+T,20))
print("Z^9 T (1,1,1): length 29 N10",indexed(Z*9+T+[(1,1,1)],10))
```
