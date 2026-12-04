```python
from collections import defaultdict, Counter
from itertools import combinations
from math import comb, sqrt
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

masks = np.arange(16)
W = np.array([[(-1)**int(i & j).bit_count() for j in masks] for i in masks])
p1 = [1,2,4,8]
p2 = [i+j for i,j in combinations(p1,2)]
cat = defaultdict(set)
for lo in range(0,65536,1024):
    c = (1-2*((np.arange(lo,lo+1024)[:,None] >> masks)&1)) @ W
    for row in c[(c[:,[7,11,13,14,15]] == 0).all(axis=1)]:
        cat[tuple(map(int,row[p2]//8))].add((int(row[0])//8,int(sum(row[p1]))//8))

# First relaxation of the assignment search: on each light Hamming layer,
# take the convex hull of feasible (twice mean, twice heavy singleton sum,
# twice pair sum). Their layer averages have degrees at most 5,3,1.
rho = 1+sqrt(2)
r = sqrt(rho)
def shell_lp(opts):
    V = np.array(sorted(opts),dtype=int)
    k = len(V)
    rows, rhs = [], []
    def add(mat,b):
        rows.append(mat.ravel())
        rhs.append(b)
    for t in range(9):
        mat = np.zeros((9,k))
        mat[t] = 1
        add(mat,1)
    for col,d in enumerate([5,3,1]):
        for t in range(8-d):
            mat = np.zeros((9,k))
            for j in range(d+2):
                mat[t+j] = (-1)**j*comb(d+1,j)*V[:,col]
            add(mat,0)
    weights = np.array([comb(8,t)/512 for t in range(9)])
    M = (weights[:,None]*V[:,0]).ravel()
    add(M,0)
    A = (weights[:,None]*V[:,1]).ravel()
    B = (weights[:,None]*(8-2*np.arange(9))[:,None]*V[:,0]).ravel()
    c = -(r*A+B)
    sol = linprog(c,A_eq=rows,b_eq=rhs,method="highs")
    target = linprog(np.zeros_like(c),A_eq=rows+[A,B],b_eq=rhs+[.75,1.25],method="highs")
    return (round(-sol.fun,9),str(Fraction(float(A@sol.x)).limit_denominator()),
            str(Fraction(float(B@sol.x)).limit_denominator()),target.success) if sol.success else None

print("pooled shell relaxation (gain,A,B,target feasible):",
      shell_lp({(m,h,sum(v)) for v in cat for m,h in cat[v]}))
print("constant-vector shell relaxations:")
for opts,n in Counter(frozenset((m,h,0) for m,h in cat[v]) for v in cat).items():
    print(n, sorted(opts),shell_lp(opts))

# Enumerate affine maps up to light-coordinate permutations and reversals:
# orient each nonzero direction lex-positive, use a sorted multiset of
# directions, and require every subset sum from the bottom vertex in cat.
verts = sorted(cat)
ids = {v:i for i,v in enumerate(verts)}
delta = lambda x,y: tuple(a-b for a,b in zip(x,y))
trans = defaultdict(dict)
for i,x in enumerate(verts):
    for j in range(i+1,len(verts)):
        trans[delta(verts[j],x)][i] = j
count = Counter()
zero_count = Counter()
zi = ids[(0,)*6]
def walk(k, corners, candidates):
    count[k] += 1
    zero_count[k,corners.count(zi)] += 1
    if k==8:
        return
    for a,(d,new) in enumerate(candidates):
        table = trans[d]
        child = []
        for e,old in candidates[a:]:
            translated = tuple(table.get(c,-1) for c in old)
            if -1 not in translated:
                child.append((e,old+translated))
        walk(k+1,corners+new,child)
for i,x in enumerate(verts):
    walk(0,(i,),[(delta(y,x),(j,)) for j,y in enumerate(verts) if j>i])
print("maps by number of active light coordinates:",sorted(count.items()))
print("maps by (active coordinates,zero corners):",sorted(zero_count.items()))
```
