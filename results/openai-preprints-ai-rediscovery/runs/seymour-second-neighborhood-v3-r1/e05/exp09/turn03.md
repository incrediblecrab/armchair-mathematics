```python
from itertools import combinations, product
from collections import Counter
from functools import reduce
from math import gcd
import sympy as sp

n, dim = 4, 10
w = [[0 if i == j else 1 + int((i,j) == (3,2)) for j in range(n)] for i in range(n)]
O = (0,)*dim
units = iter(tuple(int(i == k) for i in range(dim)) for k in range(dim))
A = [[[(O if i == 0 else next(units)) for _ in range(w[i][j])] for j in range(n)] for i in range(n)]
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def content(x): return reduce(gcd,map(abs,x),0)
def prim(x):
    g = content(x)
    if not g: return x
    if next(a for a in x if a) < 0: g = -g
    return tuple(a//g for a in x)
def pairs(a): return [sub(x,y) for x,y in combinations(a,2)]
D = [v for row in A for a in row for v in pairs(a)]
D += [add(x,y) for i,j in combinations(range(n),2) for x in A[i][j] for y in A[j][i]]
T = [[A[i][j]+[add(x,y) for k in range(n) for x in A[i][k] for y in A[k][j]]
      for j in range(n)] for i in range(n)]
def options(i):
    out=[]
    for j in range(n):
        a=T[i][j]
        if w[i][j] == 1 and len(a) == 3:
            out.append((j,[sub(a[0],x) for x in a[1:]]))
        if w[i][j] == 2:
            assert len(a) == 4
            out.extend((j,[f]) for f in pairs(a) if f not in D and tuple(-z for z in f) not in D)
    return out

def det(rows):
    a=[list(z) for z in rows]
    s=prev=1
    for i in range(len(a)-1):
        k=next((k for k in range(i,len(a)) if a[k][i]),None)
        if k is None: return 0
        if k != i: a[k],a[i]=a[i],a[k]; s=-s
        t=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k]=(t*a[j][k]-a[j][i]*a[i][k])//prev
        prev=t
    return s*a[-1][-1]

minors, contents, dims, qset, flats = Counter(), Counter(), Counter(), set(), Counter()
empty=0
for branch in product(*(options(i) for i in range(n))):
    E=sp.Matrix([f for j,fs in branch for f in fs])
    rr,cs=E.rref()
    rs=E.T.rref()[1]
    assert abs(E.extract(rs,cs).det()) == 1
    B=sp.Matrix.hstack(*E.nullspace())
    assert all(z.q == 1 for z in B)
    cols=[tuple(map(int,B[:,i])) for i in range(B.cols)]
    def pr(f): return tuple(sum(a*b for a,b in zip(f,c)) for c in cols)
    dp=[pr(f) for f in D]
    if any(not any(v) for v in dp):
        empty+=1
        continue
    tp=[[list(map(pr,a)) for a in row] for row in T]
    raw=dp+[v for row in tp for a in row for v in pairs(a)]
    contents.update(content(v) for v in raw if any(v))
    dirs=sorted(set(prim(v) for v in raw if any(v)))
    idx={v:1<<k for k,v in enumerate(dirs)}
    def bit(v): return idx.get(prim(v),0)
    forbidden=reduce(int.__or__,(bit(v) for v in dp),0)

    # A nonzero minor for every rational basis suffices for preservation
    # of the whole independence system; dependent sets cannot gain rank.
    cols2=sp.Matrix(dirs).rref()[1]
    proj=[tuple(v[j] for j in cols2) for v in dirs]
    r=len(cols2)
    indep=set()
    for I in combinations(range(len(dirs)),r):
        m=abs(det([proj[i] for i in I]))
        if m:
            minors[m]+=1
            for k in range(r+1):
                for J in combinations(I,k): indep.add(sum(1<<j for j in J))
    dims[B.cols,r,len(dirs)]+=1
    closed=set()
    for I in indep:
        F=I
        for k in range(len(dirs)):
            b=1<<k
            if (I|b) not in indep: F|=b
        if not (F & forbidden): closed.add(F)
    for F in closed:
        def card(a):
            return sum(all((b:=bit(sub(v,z))) and not (b&F) for z in a[:i])
                       for i,v in enumerate(a))
        Q=tuple(tuple(2*w[i][j]-card(tp[i][j]) for j in range(n)) for i in range(n))
        assert all(max(row)>0 for row in Q)
        assert all(Q[2][j]+Q[3][j] <= 0 for j in range(n))
        qset.add(Q)
        flats[tuple(j for j,_ in branch)]+=1
print("Impossible branches (unit equality minor):",empty)
print("(kernel dimension, arrangement rank, distinct hyperplanes):",dims)
print("Projected nonzero contents:",contents)
print("Nonzero maximal basis minors:",minors)
print("Possible exceptional primes:",sorted({int(p) for t in set(contents)|set(minors) for p in sp.factorint(t)}))
print("Admissible rational flats with branch multiplicity:",flats)
print("Distinct positive-row Q, all certified by (0,0,1,1):",len(qset))
print("Distinct sums of the last two rows:",sorted({tuple(a+b for a,b in zip(Q[2],Q[3])) for Q in qset}))
```
