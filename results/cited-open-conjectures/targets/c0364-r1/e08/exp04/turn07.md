```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Classify the only Horn-only coefficient-three cells found in turn 6,
# without using the earlier rank-eight exclusions or a stretch cutoff.
d = (0,1,2,3,4,3,2,1,0)

def small_lr(l,m,n):
    if any(a>b for a,b in zip(l,n)) or sum(n)!=sum(l)+sum(m):
        return 0
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    used,tab=[0]*len(m),{}
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        v=0
        for a in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),i))+1):
            if used[a]==m[a] or (a and used[a]==used[a-1]):
                continue
            used[a]+=1
            tab[i,j]=a
            v+=rec(k+1)
            used[a]-=1
            del tab[i,j]
            if v>=2:
                return 2
        return v
    return rec(0)

def horn():
    A,h=[],[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        shp={u:tuple(v-j for j,v in reversed(list(enumerate(u)))) for u in S}
        pre={u:tuple(sum(x<=j for x in u) for j in range(7)) for u in S}
        by=defaultdict(list)
        for u in S:
            by[sum(shp[u])].append(u)
        for i,j in product(S,repeat=2):
            for k in by[sum(shp[i])+sum(shp[j])]:
                if small_lr(shp[i],shp[j],shp[k])==1:
                    A.append([a-b for u in (i,j) for a,b in zip(pre[u],pre[k])])
                    h.append(sum(d[v+1]-d[v] for v in k))
    assert len(A)==8499
    return np.array(A,dtype=np.int32), np.array(h,dtype=np.int32)

def allpaths(i=1,p=(),z=()):
    if i==9:
        yield z
        return
    for v in product(*(range(min(d[i],a)+1) for a in p)):
        if sum(v)<=d[i]:
            yield from allpaths(i+1,v+(d[i]-sum(v),),z+(v if i<8 else ()))

def forms(x):
    # For every real as well as integral path, these forms plus their
    # assigned boundary gaps are the tableau inequalities. Diagonal row
    # multiplicities are nonnegative by telescoping diagonal ballot tests.
    ps=[()]
    f,group=[],[]
    k=0
    for i in range(1,9):
        old=tuple(x[k:k+i-1]) if i<8 else (0,)*7
        k+=i-1
        ps.append(old+(d[i]-sum(old),))
    rows=[()]+[tuple(a-b for a,b in zip(ps[i-1],ps[i])) for i in range(1,9)]
    for i in range(1,9):
        for v in ps[i]+rows[i]:
            f.append(v)
            group.append(14)
        for j in range(1,i):
            f.append(sum(rows[i-1][:j-1])-sum(rows[i][:j]))
            group.append(i-2)
            f.append(ps[i][j]-ps[i-1][j-1])
            group.append(7+j-1)
    return np.array(f,dtype=np.int32),np.array(group,dtype=np.int32)

zero=np.zeros(21,dtype=np.int32)
F,group=forms(zero)
B=np.array([forms(u)[0]-F for u in np.eye(21,dtype=np.int32)]).T.copy()
P=np.array(list(allpaths()),dtype=np.int32)
sl=P@B.T+F
assert len(P)==4274 and np.min(sl[:,group==14])>=0
Q=np.maximum(0,np.array([-np.min(sl[:,group==j],axis=1) for j in range(14)]).T)
cap=Q.max(axis=0)
assert tuple(cap)==2*d[1:-1]
H=np.zeros(tuple(cap+1),dtype=np.uint16)
np.add.at(H,tuple(Q.T),1)
for j in range(14):
    np.cumsum(H,axis=j,dtype=np.uint16,out=H)
X=np.array(list(product(*(range(v+1) for v in cap[:7]))),dtype=np.int32)
G=X+64*(X==cap[:7])
N=len(X)
H=H.reshape(N,N)
A,h=horn()
E=np.eye(7,dtype=np.int32)
C=np.vstack((A,np.hstack((E,E))))
rhs=np.r_[1-h,-np.diff(d,n=2)]
assert C.min()>=0 and rhs.max()<64
items=sorted({(tuple(map(int,np.minimum(v,b))),int(b)) for v,b in zip(C,rhs) if b>0})
C=np.array([v for v,b in items],dtype=np.int32)
rhs=np.array([b for v,b in items],dtype=np.int32)
left,right=G@C[:,:7].T,G@C[:,7:].T
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
masks=[[pack(right[:,j]>=k) for k in range(b+1)] for j,b in enumerate(rhs)]
cells=[]
for i in range(N):
    ok=pack(H[i]==3)
    for j in np.flatnonzero(left[i]<rhs):
        ok &= masks[j][rhs[j]-left[i,j]]
        if not ok:
            break
    while ok:
        bit=ok&-ok
        cells.append((i,bit.bit_length()-1))
        ok-=bit
assert len(cells)==168
print("Horn-strict c=3 clipped cells:",len(cells),flush=True)

@lru_cache(None)
def kernel(active):
    # Positive exact row dependencies certify equalities on the whole
    # real polytope. Floating point only proposes rational certificates.
    T=np.array(active,dtype=np.int32)
    k=len(T)
    lp=linprog(np.ones(k),A_eq=T.T,b_eq=np.zeros(21),bounds=(1,None),method="highs")
    if lp.success:
        weights=lp.x
    else:
        lp=linprog(np.r_[np.zeros(k),-np.ones(k)],
                   A_eq=np.hstack((T.T,np.zeros((21,k)))),b_eq=np.zeros(21),
                   A_ub=np.hstack((-np.eye(k),np.eye(k))),b_ub=np.zeros(k),
                   bounds=[(0,None)]*k+[(0,1)]*k,method="highs")
        assert lp.success
        weights=lp.x[:k]
    ww=[Fraction(float(x)).limit_denominator(10**6) for x in weights]
    den=lcm(*(x.denominator for x in ww))
    w=[int(den*x) for x in ww]
    assert min(w)>=0 and all(sum(a*int(b) for a,b in zip(w,col))==0 for col in T.T)
    rows=[v for a,v in zip(w,active) if a>0]
    ns=sp.Matrix(rows).nullspace()
    assert 1<=len(ns)<=2,("dimension bound",len(ns))
    return np.array([[int(a*lcm(*(int(v.q) for v in b))) for a in b] for b in ns],
                    dtype=np.int64).T

def projection(i,j):
    g=np.r_[X[i],X[j]]
    pts=P[np.all(Q<=g,axis=1)]
    assert len(pts)==3
    c=F+np.r_[g,0][group]
    active=tuple(sorted(set(map(tuple,B[np.all(pts@B.T+c==0,axis=0)].tolist()))))
    U=kernel(active)
    D=U.shape[1]
    h=B@pts[0]+c
    assert min(h)>=0
    rows=sorted(set((int(z),*map(int,v)) for z,v in zip(h,B@U) if np.any(v)))
    candidates=[]
    if D==1:
        candidates=[((-z,),a) for z,a in rows]
    else:
        for (z,a,b),(y,e,f) in combinations(rows,2):
            den=a*f-b*e
            if den:
                candidates.append(((b*y-f*z,e*z-a*y),den))
    vertices=set()
    for num,den in candidates:
        if den<0:
            den=-den
            num=tuple(-a for a in num)
        if all(z*den+sum(a*b for a,b in zip(co,num))>=0 for z,*co in rows):
            v=tuple(Fraction(int(x)*den+sum(int(a)*b for a,b in zip(u,num)),den)
                    for x,u in zip(pts[0],U))
            vertices.add(v)
    # The polytope is bounded (every unused count is between zero and d_i).
    # If all vertices are integral, the three enumerated integer points
    # therefore give the entire polytope by convex hull.
    assert 2<=len(vertices) and all(q.denominator==1 for v in vertices for q in v)
    assert vertices<=set(map(tuple,pts.tolist()))
    return len(vertices)

stat=Counter()
near=(2,2,2,2,0,0,0,0),(3,3,2,2,1,1,0,0)
ng=np.array([a-b for u in near for a,b in zip(u,u[1:])])
for i,j in cells:
    nv=projection(i,j)
    stat[nv]+=1
    if np.array_equal(np.minimum(ng,cap),np.r_[X[i],X[j]]):
        print("explicit Horn-only near miss",near,"vertices",nv,flush=True)
print("exact segment / triangle classification by number of vertices",sorted(stat.items()),
      "different tight-row sets",kernel.cache_info().currsize,flush=True)
```
