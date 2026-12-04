```python
from itertools import combinations
from functools import lru_cache, reduce
from math import gcd
from collections import Counter
import numpy as np

def word(*ix):
    return tuple(int(i in ix) for i in range(5))
words = [word(),word(*range(5))]+[word(i) for i in range(5)]
words += [word(i,(i+j)%5) for j in (1,2) for i in range(5)]
X = np.array([w+(1,) for w in words],dtype=np.int64)
Y = np.array([(0,0,0),(0,0,1)]+[(0,0,0)]*5+[(1,0,0)]*5+[(1,1,0)]*5,dtype=np.int64)
# Upper roof in parameters (p,d=q-p,K).
Xpy = X.tolist()
cc = tuple(range(6))
@lru_cache(None)
def minor(b,c):
    if not b: return 1
    return sum((-1)**(len(b)-1+j)*Xpy[b[-1]][v]*minor(b[:-1],c[:j]+c[j+1:])
               for j,v in enumerate(c) if Xpy[b[-1]][v])
@lru_cache(None)
def co(b):
    return [(-1)**j*minor(b,cc[:j]+cc[j+1:]) for j in cc]
perms = [[words.index(tuple(w[(a+s*i)%5] for i in range(5))) for w in words]
         for s in (1,-1) for a in range(5)]
def rep(b):
    return min(tuple(sorted(perm[v] for v in b)) for perm in perms)
def prim(v):
    den=reduce(gcd,map(abs,map(int,v)),0)
    return tuple(int(x)//den for x in v) if den else None
admissible = [(1,0,0),(0,1,0),(-5,-6,2),(-4,-2,1)]
def rays(rows):
    a = np.array(sorted(set(rows)),dtype=np.int64)
    t = np.array(list(combinations(range(len(a)),2)),dtype=int)
    u = np.cross(a[t[:,0]],a[t[:,1]])
    u = np.vstack((u,-u))
    v = u[(u@a.T>=0).all(axis=1)]
    return tuple(sorted({prim(x) for x in v if np.any(x)}))
def fulldim(r):
    return len(r)>=3 and any(np.dot(np.cross(r[0],r[i]),j)!=0 for i in range(1,len(r)) for j in r[i+1:])

support = {}
seen=set()
for b in combinations(range(17),6):
    if b in seen: continue
    seen.update(tuple(sorted(perm[v] for v in b)) for perm in perms)
    det=minor(b,cc)
    if not det: continue
    adj=np.array([[(1 if det>0 else -1)*(-1)**i*v for v in co(b[:i]+b[i+1:])]
                   for i in range(6)],dtype=np.int64)
    c = adj.T @ Y[list(b)]
    slack = X@c-abs(det)*Y
    rows = {prim(v) for v in slack if np.any(v)} | set(admissible)
    if tuple(rows) not in ():  # Full-dimensional support on the admissible cone
        r = rays(rows)
        if fulldim(r):
            support[b] = (r,abs(det),c)
walls=set()
for r,det,c in support.values():
    for a,b in combinations(r,2):
        v = np.cross(a,b)
        w = np.array(r)@v
        if np.all(w>=0) or np.all(w<=0):
            x = prim(v)
            if x: walls.add(min(x,tuple(-u for u in x)))
chambers = {rays(admissible)}
for v in sorted(walls):
    new=set()
    for r in chambers:
        dots=np.array(r)@v
        if min(dots)<0<max(dots):
            facets=[]
            for a,b in combinations(r,2):
                n=np.cross(a,b)
                vals=np.array(r)@n
                if np.any(vals<0): n,vals=-n,-vals
                if np.any(vals>0) and np.all(vals>=0): facets.append(prim(n))
            for n in (v,tuple(-u for u in v)):
                rr=rays(facets+[n])
                assert fulldim(rr)
                new.add(rr)
        else: new.add(r)
    chambers=new
print("upper support basis orbits",len(support),"upper chambers",len(chambers))
print("walls",sorted(walls))
for i,r in enumerate(sorted(chambers)):
    mid=np.sum(r,axis=0)
    active=[]
    denom=[]
    for b,(rb,det,c) in support.items():
        slack=X@c-det*Y
        if np.all(slack@mid>=0):
            active.append(b)
            denom.append(det//reduce(gcd,map(abs,c.flatten()),det))
    print("chamber",i,"rays",r,"roof coefficient denominators",dict(Counter(denom)))
print("lower roof uses (p',d,K')=(H-p-d,d,4H); shear in mP is H*(sum(w)-m)")
```
