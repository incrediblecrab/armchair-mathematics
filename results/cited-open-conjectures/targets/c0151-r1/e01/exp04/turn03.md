```python
import itertools, math, time
from collections import Counter
import numpy as np

# The seven cyclic pairs (i,i+1 mod 7) in KG(7,2).
E = [{i,(i+1)%7} for i in range(7)]
B = np.array([[int(e.isdisjoint(f)) for f in E] for e in E], dtype=np.int64)
C = np.array([[int(i in e) for e in E] for i in range(7)], dtype=np.int64)
J = np.ones((7,7),dtype=np.int64)
grams = {}
def add(name,N,d):
    H = 4*d*d*J-9*(d*B+N)**2
    g = math.gcd(*map(int,H.flat))
    if g:
        H //= g
    grams.setdefault(H.tobytes(),(name,H))

add("zero",0*J,1)
for k in range(1,22):
    add("incidence",k*(7*C.T@C-4*J),140)
K = 3*np.eye(3,dtype=np.int64)-1
I = np.eye(3,dtype=np.int64)
for T in itertools.combinations(range(7),3):
    if any(not B[i,j] for i,j in itertools.combinations(T,2)):
        continue
    L = np.zeros((7,3),dtype=np.int64)
    free = []
    for i in range(7):
        a = B[i,list(T)]
        if sum(a)==2:
            L[i] = 4*(1-a)
        else:
            assert sum(a)==1
            j = int(np.argmax(a))
            k,l = [h for h in range(3) if h!=j]
            free.append((i,[0*I[j],-I[j],-2*I[j],-3*I[j],-4*I[j],
                            2*I[k],2*I[l],4*I[k],4*I[l],
                            3*I[k]+I[l],I[k]+3*I[l]]))
    for vectors in itertools.product(*(opts for _,opts in free)):
        for (i,_),v in zip(free,vectors):
            L[i]=v
        add("triangle", L@K@L.T,48)
for h in range(7):
    L = np.zeros((7,3),dtype=np.int64)
    for i in range(6):
        L[(h+1+i)%7] = 4*I[i//2]
    for a,b in itertools.product(range(-3,6),repeat=2):
        L[h] = [a,b,0]
        add("path",L@K@L.T,48)

items=list(grams.values())
names=[name for name,_ in items]
H=np.array([h for _,h in items])
print("exact Gram certificates",len(H),flush=True)

# For an ordering of weights, its closed cone has seven generators:
# the indicator vectors of the successively larger prefixes.
# Fix the largest coordinate at 0 by rotation; reflection reverses its neighbors.
cones=[]
for perm in itertools.permutations(range(1,7)):
    if perm[0]>3:
        continue
    order=(0,)+perm
    R=np.cumsum(np.eye(7,dtype=np.int64)[list(order)],axis=0)
    cones.append((order,R))

used=Counter()
bad=[]
depths=Counter()
work=0
deadline=time.monotonic()+175
def cover(R,depth):
    global work
    work+=1
    F=(R@H)@R.T
    ok=np.flatnonzero((F>=0).all(axis=(1,2)))
    if len(ok):
        used[names[ok[0]]]+=1
        depths[depth]+=1
        return True
    if depth>=9 or time.monotonic()>deadline:
        return False

    # Pick a Gram valid on every ray, then cut one of its offending
    # cross terms. Split choices are heuristic; acceptance is integer-only.
    D=F.diagonal(axis1=1,axis2=2)
    eligible=np.flatnonzero((D>=0).all(axis=1))
    if len(eligible):
        costs=(F[eligible]<0).sum(axis=(1,2))
        h=eligible[costs.argmin()]
        i,j=np.where(np.triu(F[h]<0,1))
    else:
        i,j=np.triu_indices(7,1)
    unit=R/R.sum(axis=1)[:,None]
    k=((unit[i]-unit[j])**2).sum(axis=1).argmax()
    a,b=int(i[k]),int(j[k])
    midpoint=R[a]+R[b]
    midpoint//=math.gcd(*map(int,midpoint))
    for side in [a,b]:
        child=R.copy()
        child[side]=midpoint
        if not cover(child,depth+1):
            return False
    return True

for order,R in cones:
    if not cover(R,0):
        bad.append(order)
    if time.monotonic()>deadline:
        break
print("order cones checked",sum(1 for o,_ in cones if o<=order),
      "of",len(cones),"unresolved",len(bad),"nodes",work)
print("first unresolved",bad[:8],"leaf depths",dict(depths),"Grams used",dict(used))
```
