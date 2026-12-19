```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from math import gcd
from hashlib import sha256
import time
import numpy as np
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

start=time.monotonic()
orders=sorted(set(permutations((1,1,3,3))))
P=[tuple(map(int,np.cumsum(o)[:-1])) for o in orders]
rev=[orders.index(o[::-1]) for o in orders]
types=[s for s in combinations_with_replacement(range(6),3) if s<=tuple(sorted(rev[i] for i in s))]

def lr(a,b,c,cap=None):
    n=len(c)
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):return 0
    used=[0]*n
    ans=0
    def row(i,prev):
        nonlocal ans
        if i==n:
            assert tuple(used)==tuple(b)
            ans+=1
            return
        left=c[i]-a[i]
        m=i+1
        hi=[min(b[j]-used[j],left if j==0 else used[j-1]-used[j]) for j in range(m)]
        lo=[max(0,(b[j+n-1-i] if j+n-1-i<n else 0)-used[j]) for j in range(m)]
        if any(x>y for x,y in zip(lo,hi)):return
        high=[0]*(m+1); low=[0]*(m+1)
        for j in reversed(range(m)):
            high[j]=high[j+1]+hi[j]; low[j]=low[j+1]+lo[j]
        if not low[0]<=left<=high[0]:return
        cur=[0]*m
        def put(j,rem,edge):
            if j==m:
                assert rem==0
                for h,v in enumerate(cur):used[h]+=v
                row(i+1,cur)
                for h,v in enumerate(cur):used[h]-=v
                return
            u=min(hi[j],rem-low[j+1])
            if i:u=min(u,edge-a[i]-(left-rem))
            for z in range(max(lo[j],rem-high[j+1]),u+1):
                cur[j]=z
                put(j+1,rem-z,edge+(prev[j] if j<len(prev) else 0))
                if cap is not None and ans>=cap:return
        put(0,left,a[i-1] if i else 0)
    row(0,[])
    return ans

assert lr((4,2,0),(4,2,0),(6,4,2))==3
horn=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    part={i:tuple(i[k]-k for k in reversed(range(r))) for i in S}
    wt={i:sum(part[i]) for i in S}
    for i,j,l in combinations_with_replacement(S,3):
        if wt[i]+wt[j]+wt[l]==r*(8-r) and lr(part[i],part[j],part[tuple(7-z for z in l[::-1])],2)==1:
            horn.extend(sorted(set(permutations((i,j,l)))))
assert len(horn)==8499
q={}
for k,p in enumerate(P):
    val={i:[sum(z<t for z in i) for t in p] for i,_,_ in horn}
    for ax in range(3):q[k,ax]=np.array([val[h[ax]] for h in horn],dtype=np.int64)
rank=np.array([len(i) for i,_,_ in horn])[:,None]
eye=np.eye(9,dtype=np.int64)
def normals(s,w):
    A=8*np.hstack([q[k,ax] for ax,k in enumerate(s)])-rank*w
    return np.unique(np.vstack((eye,A//np.gcd.reduce(abs(A),axis=1)[:,None])),axis=0)
def bits(Z):
    return [int.from_bytes(b.tobytes(),"little") for b in np.packbits(Z,axis=1,bitorder="little")]
def cone(A):
    lookup=set(map(tuple,A))
    if any(tuple(-a) in lookup for a in A):return None,None
    lp=linprog(np.ones(9),A_ub=-A,b_ub=-np.ones(len(A)),bounds=(None,None),method="highs")
    den=A@np.rint(lp.x*20000).astype(np.int64)
    assert min(den)>0
    R=C=eye
    while True:
        S=A@R.T; bad=S.min(axis=0)<0
        if not bad.any():break
        for k in np.unique(np.argmin(S[:,bad]/den[:,None],axis=0)):
            a=A[k]; v=R@a
            if min(v)>=0:continue
            Z=R@C.T==0; fs=bits(Z); rs=bits(Z.T)
            out=R[v>=0].tolist()
            for i in np.flatnonzero(v>0):
                for j in np.flatnonzero(v<0):
                    h=fs[i]&fs[j]
                    if h.bit_count()<7:continue
                    hits=(1<<len(R))-1
                    while h and hits.bit_count()>2:
                        b=h&-h; h-=b; hits&=rs[b.bit_length()-1]
                    if hits.bit_count()==2:
                        z=[int(v[i])*int(y)-int(v[j])*int(x) for x,y in zip(R[i],R[j])]
                        g=reduce(gcd,z);out.append([x//g for x in z])
            R=np.array(out,dtype=np.int64); C=np.vstack((C,a))
            assert R.max()<10**8
    masks=bits(S==0); facets=[]
    for i in sorted(range(len(A)),key=lambda i:-masks[i].bit_count()):
        if not any((masks[i]&masks[j])==masks[i] for j in facets):facets.append(i)
    return R,A[facets]

def simplices(mask,d,facets):
    indices=[i for i in range(mask.bit_length()) if mask>>i&1]
    if len(indices)==d:
        yield indices
        return
    pivot=min(indices,key=lambda i:sum(not(f>>i&1) and bool(f&mask) for f in facets))
    cuts=sorted({mask&f for f in facets if not(f>>pivot&1) and mask&f},key=int.bit_count,reverse=True)
    maximal=[]
    for c in cuts:
        if any(c&b==c for b in maximal):continue
        maximal.append(c)
        for I in simplices(c,d-1,facets):yield I+[pivot]

subset=((np.arange(512)[:,None]>>np.arange(9))&1).astype(np.int64)
def minima(R,F,w):
    R=R*(8//np.gcd(8,R@w))[:,None]
    assert not np.any((R@w)%8) and reduce(gcd,[8]+w.tolist())==1
    V=R@F.T; faces=bits(V.T==0); found=set(); nsimp=0
    for I in simplices((1<<len(R))-1,9,faces):
        B=R[I]
        assert abs(DomainMatrix.from_list(B.tolist(),ZZ).det())==8
        nsimp+=1
        T=subset@V[I]
        good=(T>0).all(axis=1)
        for v in V:
            good &= ~(T>v).all(axis=1)
        found.update(map(tuple,(subset[good]@B).tolist()))
    return sorted(found),nsimp

def boundary(s,x):
    p=[tuple(sum(v for j,v in zip(P[k],x[3*i:3*i+3]) if h<j) for h in range(8)) for i,k in enumerate(s)]
    assert sum(map(sum,p))%8==0
    d=sum(map(sum,p))//8
    return p[0],p[1],tuple(d-v for v in p[2][::-1])

tot=Counter(); ns=0; records=[]; first=None; small=[]
for s in types:
    tag="".join(map(str,s)); w=np.concatenate([P[k] for k in s])
    A=normals(s,w); R,F=cone(A)
    if R is None:
        print(tag,"opposite proper inequalities: no strict points",flush=True)
        continue
    seeds,ntri=minima(R,F,w);ns+=ntri
    assert len(seeds)>0
    h=Counter()
    for x in seeds:
        assert (A@x).min()>0
        a,b,c=boundary(s,x)
        v=lr(a,b,c)
        assert v>0
        h[v]+=1;tot[v]+=1
        records.append((tag,x,v))
        if v<4:small.append((tag,x,v,a,b,c))
        if first is None or v<first[0]:first=(v,tag,x,a,b,c)
    print(tag,"minima",len(seeds),"exact LR histogram",dict(sorted(h.items())),
          "first seed",seeds[0],"elapsed",round(time.monotonic()-start,1),flush=True)
print("TOTAL",len(records),"unimodular simplices",ns,"histogram",dict(sorted(tot.items())))
print("small seeds",small,"minimum example",first)
print("sha256 of ASCII lines tag:comma-separated-drops:count with final LF",
      sha256("".join(f"{t}:{','.join(map(str,x))}:{v}\n" for t,x,v in records).encode()).hexdigest())
```
