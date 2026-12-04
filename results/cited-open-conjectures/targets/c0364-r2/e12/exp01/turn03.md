```python
from itertools import combinations, permutations
from functools import cache
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

def words(m):
    def extend(w, u):
        if u == m:
            yield w
        for t in range(len(m)):
            if u[t] < m[t] and (not t or u[t] < u[t-1]):
                v = list(u)
                v[t] += 1
                yield from extend(w+(t+1,), tuple(v))
    return list(extend((), (0,)*len(m)))

for m in [(3,1,1), (2,2,2)]:
    w = words(m)
    print("content", m, "lattice words", ["".join(map(str,v)) for v in w],
          "counts (same-row allowed, same-column allowed) at consecutive positions",
          [(sum(v[i] >= v[i+1] for v in w),sum(v[i] < v[i+1] for v in w))
           for i in range(sum(m)-1)], flush=True)

@cache
def rigid(a,b,c):
    if any(v>w for v,w in zip(a,c)):
        return False
    cells=[(i,j) for i in range(len(a)) for j in range(c[i]-1,a[i]-1,-1)]
    u=[0]*len(b)
    tab={}
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ways=0
        for t in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if u[t]==b[t] or (t and u[t]==u[t-1]):
                continue
            u[t]+=1
            tab[i,j]=t
            ways+=rec(k+1)
            del tab[i,j]
            u[t]-=1
            if ways>=2:
                break
        return ways
    return rec(0)==1

F=[]
labels=[]
for r in range(1,8):
    ss=list(combinations(range(8),r))
    part={I:tuple((j-i) for i,j in reversed(list(enumerate(I)))) for I in ss}
    bysize={}
    for I in ss:
        bysize.setdefault(sum(part[I]),[]).append(I)
    for I in ss:
        for J in ss:
            for K in bysize.get(sum(part[I])+sum(part[J]),[]):
                if rigid(part[I],part[J],part[K]):
                    F.append([int(i in I) for i in range(8)]
                             +[int(0 in J),sum(j<3 for j in J)]
                             +[-int(i in K) for i in range(8)])
                    labels.append((I,J,K))
F=np.array(F,dtype=np.int64)
assert F.shape==(8499,18)
X=[]
for k,p,q in [(5,2,1),(6,0,2)]:
    for S in combinations(range(8),k):
        X.append([sum(s>i for s in S) for i in range(8)]+[p,q]
                 +[sum(s>=i for s in S) for i in range(8)])
X=np.array(X,dtype=np.int64)
V=F@X.T
eye=np.eye(18,dtype=np.int64)
trace=np.array([1]*8+[1,3]+[-1]*8)
witness_facet=tuple(tuple(i-1 for i in a) for a in ((1,2,3,5,7),(1,4,5,6,7),(3,4,5,6,8)))
j=labels.index(witness_facet)
print("single obstruction (H(seed), number of placements), separately by content:",
      sorted(Counter(map(int,V[j,:56])).items()),sorted(Counter(map(int,V[j,56:])).items()),flush=True)
assert V[j].min()>=3

def small_witness():
    A=[trace,eye[7],eye[8],F[j]]+[eye[i]-eye[i+1] for i in (*range(7),*range(10,17))]
    lb=[0,0,2,2]+[1]*14
    ub=[0,0,2,2]+[np.inf]*14
    used=set()
    x0=np.zeros(18)
    x0[9]=2
    for attempt in range(20):
        res=milp(eye[10:].sum(axis=0).astype(float),integrality=np.ones(18),
                 bounds=Bounds(x0,np.inf),
                 constraints=LinearConstraint(csr_matrix(np.array(A)),np.array(lb),np.array(ub)),
                 options={"time_limit":5})
        if res.x is None:
            break
        x=np.rint(res.x).astype(np.int64)
        violated=np.flatnonzero(F@x<2)
        if len(violated)==0:
            return x
        new=[int(t) for t in violated if int(t) not in used]
        if not new:
            break
        A.extend(F[new])
        lb.extend([2]*len(new))
        ub.extend([np.inf]*len(new))
        used.update(new)
    return np.array([35,30,25,24,13,12,1,0,2,29,45,39,38,33,28,23,12,11],dtype=np.int64)

x=small_witness()
l=tuple(map(int,x[:8]))
n=tuple(map(int,x[10:]))
p,q=map(int,x[8:10])
m=(p+q,q,q)
H=F@x
assert p>=2 and q>=2 and trace@x==0 and l[-1]==0 and n[-1]>=0
assert all(v[t]>v[t+1] for v in (l,n) for t in range(7))
assert H.min()==H[j]==2 and (H[:,None]-V).min(axis=0).max()<0
print("independently checked boundary",l,m,n,"H summands",
      sum(l[i] for i in labels[j][0]),sum((m+(0,)*5)[i] for i in labels[j][1]),
      sum(n[i] for i in labels[j][2]),"minimum of all 8499",int(H.min()),flush=True)

# Jacobi-Trudi on the three-row content, followed by three Pieri steps.
# At row i, a,b are lengths of the two intermediate partitions in the preceding row.
def pieri(d):
    @cache
    def rec(i,a,b,u,v):
        if i==8:
            return int(u==v==0)
        if n[i]>b:
            return 0
        ans=0
        for y in range(l[i],min(n[i],l[i-1] if i else n[i],l[i]+u)+1):
            for z in range(y,min(n[i],a,y+v)+1):
                ans+=rec(i+1,y,z,u-y+l[i],v-z+y)
        return ans
    if min(d)<0 or sum(d)!=sum(n)-sum(l):
        return 0
    ans=rec(0,n[0],n[0],d[0],d[1])
    rec.cache_clear()
    return ans

total=0
for s in permutations(range(3)):
    d=tuple(m[i]-i+s[i] for i in range(3))
    sign=(-1)**sum(s[i]>s[k] for i in range(3) for k in range(i+1,3))
    c=pieri(d)
    print("Pieri strip sizes",d,"sign",sign,"chain count",c,flush=True)
    total+=sign*c
print("exact base LR by signed sum",total,flush=True)
```
