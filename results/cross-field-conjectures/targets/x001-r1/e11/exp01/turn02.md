```python
from itertools import product
from functools import reduce
from math import gcd, isqrt
from fractions import Fraction as Q
from collections import Counter

# Project out the entire 3x3 core before optimizing any slopes.
# Each side is a simplex with three slack atoms d_i - sum_j |R_ij|
# and three edge atoms: uniform weight on the first g=1,2,3 edges.
# Every triangle's edges can be put in decreasing weight order by a
# vertex permutation. Its two sides can be permuted independently.
edges = [(0,1),(0,2),(1,2)]
atoms = []
for k in range(6):
    w = tuple(12//(2*(k-2)) if k>=3 and j<k-2 else 0 for j in range(3))
    ell = tuple(sum(v for v,e in zip(w,edges) if i in e) for i in range(3))
    d = tuple(v + 12*(k==i) for i,v in enumerate(ell))
    atoms.append((w,ell,d))
assert all(sum(d)==12 for _,_,d in atoms)

def add(*vs):
    return tuple(map(sum,zip(*vs)))
def mul(c,v):
    return tuple(c*x for x in v)
def dot(v,w):
    return sum(x*y for x,y in zip(v,w))
def primitive(v):
    g = reduce(gcd,v,0)
    return tuple(x//g for x in v) if g else tuple(v)

unit = [tuple(int(i==j) for j in range(12)) for i in range(12)]
L = (12,)*6+(0,)*6
L2 = (0,)*6+(12,)*6
ell = [tuple(a[1][i] for a in atoms) for i in range(3)]
d = [tuple(a[2][i] for a in atoms) for i in range(3)]
# X_ij=(1-2e_i)^T P (1-2e_j) has row sums r_i, column sums c_j,
# and |X_ij|<=u_ij. The 3 singleton-flip vectors form a basis whose
# sum is 1. Feasibility of X is exactly capacitated bipartite flow.
r = [add(L,mul(-2,v+(0,)*6)) for v in d]
c = [add(L2,mul(-2,(0,)*6+v)) for v in d]
u = [[add(L,mul(-2,ell[i]+ell[j])) for j in range(3)] for i in range(3)]
initial = [add(unit[i],unit[6+j]) for i,j in product(range(6),repeat=2)]
rows = set()
def put(v):
    # Remove the equality sum x_A = sum x_B from the representation.
    z=v[-1]
    h=primitive(add(v,(z,)*6+(-z,)*6))
    if min(dot(h,x) for x in initial)<0:
        rows.add(h)
for row in u:
    for h in row:
        put(h)
for I,J in product(product((0,1),repeat=3),repeat=2):
    diff=add((0,)*12,*(r[i] for i in range(3) if I[i]),
             *(mul(-1,c[j]) for j in range(3) if J[j]))
    cap=add((0,)*12,*(u[i][j] for i,j in product(range(3),repeat=2) if I[i]!=J[j]))
    put(add(cap,diff))
    put(add(cap,mul(-1,diff)))
print("nontrivial projected flow inequalities",len(rows),flush=True)

# Exact projective double description, starting with simplex x simplex.
# Two distinct old vertices form an edge iff no third vertex is incident
# to all their common tight facets. Affine dimension is ten.
V=initial
F=[sum(1<<i for i in range(12) if x[i]==0) for x in V]
nf=12
for h in sorted(rows,key=lambda h:(sum(dot(h,x)<0 for x in initial),h)):
    val=[dot(h,x) for x in V]
    neg=[i for i,v in enumerate(val) if v<0]
    if not neg:
        continue
    pos=[i for i,v in enumerate(val) if v>0]
    zero=[i for i,v in enumerate(val) if v==0]
    incid=[0]*nf
    for i,f in enumerate(F):
        while f:
            t=f&-f
            incid[t.bit_length()-1] |= 1<<i
            f-=t
    newV=[V[i] for i in pos+zero]
    newF=[F[i] for i in pos]+[F[i]|(1<<nf) for i in zero]
    for i in neg:
        for j in pos:
            common=F[i]&F[j]
            if common.bit_count()<9:
                continue
            possible=((1<<len(V))-1)^((1<<i)|(1<<j))
            f=common
            while f and possible:
                t=f&-f
                possible &= incid[t.bit_length()-1]
                f-=t
            if possible:
                continue
            x=primitive(tuple(val[j]*a-val[i]*b for a,b in zip(V[i],V[j])))
            newV.append(x)
            newF.append(common|(1<<nf))
    V,F=newV,newF
    nf+=1
assert all(sum(x[:6])==sum(x[6:])>0 and min(x)>=0 for x in V)
assert len(set(V))==len(V)
assert all(min(dot(h,x) for x in V)>=0 for h in rows)

def unpack(x):
    w=tuple(sum(x[k]*atoms[k][0][i] for k in range(6)) for i in range(3))
    d=tuple(sum(x[k]*atoms[k][2][i] for k in range(6)) for i in range(3))
    return w,d
def budget(x):
    w,d=unpack(x)
    return Q(2*sum(w),sum(d))
canon=sorted(set(tuple(sorted((x[:6],x[6:]))) for x in V))
hard=[(x,y) for x,y in canon if budget(x)+budget(y)>1]
print("vertices",len(V),"mod transpose",len(canon),
      "excluded by elementary bound F<=2 sum(w)",len(canon)-len(hard),
      "remaining",len(hard),flush=True)
print("remaining budget sums",dict(sorted(Counter(budget(x)+budget(y) for x,y in hard).items())),flush=True)

# Independent exact lower bounds on the fully free-vector-optimized
# terms at every remaining vertex. Slopes k/4, radicals rounded down.
B=2**24
grid=(-48,-24,-16,-12,-8,-6,-4,-3,-2,-1,0,1,2,3,4,6,8,12,16,24,48)
feature=[]
for k in product(grid,repeat=3):
    if k>tuple(-z for z in k):
        continue
    z=tuple(v*v for v in k)
    rad=tuple(isqrt(B*B*((z[i]-z[j])**2+64*(k[i]-k[j])**2)) for i,j in edges)
    feature.append((rad+tuple(-B*t for t in z),k))
def sidekey(x):
    return primitive(sum(unpack(x),()))
sides=sorted(set(sidekey(x) for pair in hard for x in pair))
best={}
for v in sides:
    score,k=max((dot(v,f),k) for f,k in feature)
    best[v]=(Q(score,16*B*sum(v[3:])),k)
def result(pair):
    x,y=pair
    a,b=best[sidekey(x)],best[sidekey(y)]
    return (a[0]+b[0],sidekey(x),sidekey(y),a[1],b[1])
ranked=sorted((result(pair) for pair in hard),reverse=True)
print("distinct hard side profiles",len(sides),"grid ties",sum(row[0]==1 for row in ranked))
for row in ranked[:8]:
    print("exact lower, (weights,d) per side, k per side:",row)
if len(hard)<=40:
    print("remaining profiles modulo transpose:",[(sidekey(x),sidekey(y)) for x,y in hard])
```
