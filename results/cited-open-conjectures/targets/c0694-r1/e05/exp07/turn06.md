```python
from itertools import permutations, product, combinations
from collections import Counter
from math import gcd, prod
import numpy as np

# Direct certificate from the swap equations, independent of character
# tables or branching rules: find Q with Q(0) != 0 and ||Q(T)h||^2 = 0.
def swap(p,i,j):
    q=list(p)
    q[i],q[j]=q[j],q[i]
    return tuple(q)

def typ(p):
    seen=set()
    out=[]
    for i in range(len(p)):
        if i not in seen:
            k=0
            while i not in seen:
                seen.add(i)
                k+=1
                i=p[i]
            out.append(k)
    return tuple(sorted(out,reverse=True))

pts=[(i,1) for i in range(7)]+[(1,0)]
H=set()
for a,b,c,d in product(range(7),repeat=4):
    if (a*d-b*c)%7==1:
        H.add(tuple(7 if not (v:=(c*x+d*y)%7) else
                    (a*x+b*y)*pow(v,-1,7)%7 for x,y in pts))
P=list(permutations(range(8)))
idx={p:i for i,p in enumerate(P)}
cos={}; reps=[]
for p in P:
    if p not in cos:
        i=len(reps); reps.append(p)
        for h in H:
            cos[tuple(h[x] for x in p)]=i
assert (len(H),len(reps),len(cos))==(168,240,40320)
A=np.zeros((240,240),dtype=np.int64)
trans=list(combinations(range(8),2))
for i,p in enumerate(reps):
    for j,k in trans:
        A[i,cos[swap(p,j,k)]]+=1
assert A.max()==1 and np.array_equal(A,A.T)
sg=np.array([(-1)**sum(p[j]>p[k] for j,k in trans) for p in reps])
u=np.zeros(240,dtype=np.int64); u[0]=1
for k in (28,4,2,-4,-2,-8,-28):
    u=A@u-k*u
u//=gcd(*map(int,u))
if u[0]<0: u=-u
adj=A[0]!=0
g=np.zeros(240,dtype=np.int64); g[0]=20
g[(sg==1)&(u==0)]=3
g[(sg==1)&(u==-2)]=4
g[adj]=-1
assert sum(u[sg==1])==sum(u[sg==-1])==0

# h = u tensor g on one split, zero off that split. Its autocorrelation
# vanishes outside the split stabilizer. Within the stabilizer it factors.
simple=np.array([[cos[swap(r,j,j+1)] for r in reps] for j in range(7)],
                dtype=np.uint8)
action=np.empty((40320,240),dtype=np.uint8)
action[0]=np.arange(240)
cu=Counter(); cg=Counter()
for i,p in enumerate(P):
    if i:
        j=next(j for j in range(7) if p[j]>p[j+1])
        q=swap(p,j,j+1)
        action[i]=simple[j,action[idx[q]]]
    a=action[i]
    t=typ(p)
    cu[t]+=int(u@u[a]); cg[t]+=int(g@g[a])
ac=Counter()
for s,v in cu.items():
    for t,w in cg.items():
        ac[tuple(sorted(s+t,reverse=True))]+=v*w

def parts(n,k=16):
    if not n:
        yield ()
    for i in range(min(n,k),0,-1):
        for r in parts(n-i,i):
            yield (i,)+r

def representative(t):
    p=[]; i=0
    for k in t:
        p.extend(list(range(i+1,i+k))+[i])
        i+=k
    return tuple(p)

# For each class representative p, group all 120 position swaps by type
# of tp. Iterating this matrix from delta_id gives the coefficient of
# each individual permutation of a given type in the group-algebra T^j.
types=list(parts(16))
ix={t:i for i,t in enumerate(types)}
step=[]
for t in types:
    p=representative(t)
    ctr=Counter(ix[typ(swap(p,i,j))] for i,j in combinations(range(16),2))
    assert sum(ctr.values())==120
    step.append(tuple(ctr.items()))
v=[int(t==(1,)*16) for t in types]
weights=[(i,ac[t]) for i,t in enumerate(types) if ac[t]]
mom=[]
for j in range(483):
    mom.append(sum(v[i]*w for i,w in weights))
    v=[sum(v[i]*w for i,w in row) for row in step]
assert mom[0]==int(u@u)*int(g@g)
assert mom[1]==int(u@(A@u))*int(g@g)+int(u@u)*int(g@(A@g))

def polynomial(roots):
    p=[1]
    for k in roots:
        p=[-k*a+b for a,b in zip(p+[0],[0]+p)]
    return p

def normsq(q):
    return sum(a*b*mom[i+j] for i,a in enumerate(q) for j,b in enumerate(q))

# Discover roots by interpolation; the final squared-norm calculation
# certifies the much shorter polynomial without assuming any spectrum.
roots=list(range(-120,121))
p=polynomial(roots)
support=[]
for k in roots:
    q=[0]*(len(p)-1)
    q[-1]=p[-1]
    for i in range(len(q)-2,-1,-1):
        q[i]=p[i+1]+k*q[i+1]
    assert p[0]==-k*q[0]
    if sum(a*b for a,b in zip(q,mom)):
        support.append(k)
q=polynomial(support)
square=normsq(q)
print("global classes, nonzero autocorrelation class sums:",len(types),len(weights))
print("first four exact <h,T^j h>:",mom[:4])
print("roots of Q:",support)
print("Q(0):",q[0])
print("exact squared norm of Q(T)h:",square)
assert q[0]!=0 and square==0
```

