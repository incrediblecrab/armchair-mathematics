```python
from itertools import permutations, product
from math import comb, lcm
from fractions import Fraction as Q
from collections import defaultdict
from time import monotonic
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Rank-aware 6+1+1+1 certificate for arbitrary subfamilies of the four-layer.
# For a root S remember, simultaneously for each j, whether none, some, or
# all j-subsets occur as traces. At j=0 also remember whether EVERY member
# of the ambient layer disjoint from S is present. This last bit computes t
# exactly at rank four. No permutation invariance is imposed on the family.
start=monotonic()
pc=int.bit_count
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def subs(x):
    y=x
    while True:
        yield y
        if not y:break
        y=(y-1)&x

keys=[]
def var():
    keys.append(None);return len(keys)-1
rr=[];cc=[];dd=[];rhs=[]
def eq(terms,b=0):
    i=len(rhs);rhs.append(b)
    for j,w in terms:
        if w:rr.append(i);cc.append(j);dd.append(w)
def root(m,k,s,z):
    key=m,k,s,z
    if key not in roots:roots[key]=var()
    return roots[key]
roots={};states={};bases=[]
scale=var()
for k in range(4):
    r=4-k
    lay=[x for x in range(64) if pc(x)==r]
    ix={x:i for i,x in enumerate(lay)}
    perms=np.array([[ix[sum(1<<p[j] for j in range(6) if x>>j&1)] for x in lay]
                    for p in permutations(range(6))],np.int32)
    seen=np.zeros(1<<len(lay),bool);A=[]
    for a in range(len(seen)):
        if seen[a]:continue
        A.append(a)
        sel=[i for i in range(len(lay)) if a>>i&1]
        seen[(1<<perms[:,sel]).sum(axis=1)]=True
    A=np.array(A,np.int32)
    ids=[var() for a in A]
    bases.append((k,A,ids))
    eq([(i,1) for i in ids]+[(scale,-1)])
    for s in range(5):
        h=defaultdict(lambda:np.zeros(len(A),np.int32))
        for x in range(64):
            if pc(x)!=s:continue
            cnt=np.zeros((len(A),s+1),np.int16)
            for y in subs(x):
                cell=sum(1<<j for j,v in enumerate(lay) if v&x==y)
                cnt[:,pc(y)]+=(A&cell)!=0
                if y==0:dense=((A&cell)==cell)
            cap=np.array([C(s,j) for j in range(s+1)])
            sig=((cnt>0).astype(np.int8)+(cnt==cap)).tolist()
            for i,(z,f) in enumerate(zip(sig,dense)):h[tuple(z)+(int(f),)][i]+=1
        states[6,k,s]=sorted(h)
        for z,ct in h.items():
            eq([(ids[i],int(ct[i])) for i in np.flatnonzero(ct)]+[(root(6,k,s,z),-C(6,s))])
print("exact six-point fiber orbits",[len(a) for k,a,ids in bases],flush=True)

def terminal(s,z):
    sh=int(all(x==2 for x in z[:-1]))
    return (sh,int(s==4 and sh and not z[-1]))
def union(a,b):
    if not a:return (b,)
    if not b:return (a,)
    if max(a,b)==2:return (2,)
    return (1,2)
def enlarge(a,b,s,j):
    # The j-subsets of the enlarged root split into two disjoint classes.
    vals=([a[j]] if j<=s else [])+([b[j-1]] if j>0 else [])
    return 2 if min(vals)==2 else int(max(vals)>0)

for m in range(6,9):
    for k in range(9-m):
        for s in range(5):
            out=[defaultdict(list) for _ in range(4)]
            for a,b in product(states[m,k,s],states[m,k+1,s]):
                d=var()
                out[0][a].append(d);out[1][b].append(d)
                dense=a[-1]&b[-1]
                poss=(tuple(z)+(dense,) for z in product(*(union(a[j],b[j]) for j in range(s+1))))
                if m==8:
                    zs=sorted({terminal(s,z) for z in poss})
                else:zs=list(poss)
                if len(zs)==1:out[2][zs[0]].append(d)
                else:
                    ds=[var() for z in zs]
                    eq([(i,1) for i in ds]+[(d,-1)])
                    for i,z in zip(ds,zs):out[2][z].append(i)
                if s<4:
                    z=tuple(enlarge(a,b,s,j) for j in range(s+2))+(a[-1],)
                    if m==8:z=terminal(s+1,z)
                    out[3][z].append(d)
            for i,(mm,kk,ss) in enumerate(((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1))):
                if ss>4:continue
                if mm>m:
                    dest=states.setdefault((mm,kk,ss),set())
                    # Every orientation has the same parent distribution.
                    # Zeros for states absent from one orientation are imposed below.
                    dest.update(out[i])
                for z,ids in out[i].items():
                    eq([(d,1) for d in ids]+[(root(mm,kk,ss,z),-1)])
                if mm>m: 
                    # The marginals on the enumerated states sum to scale;
                    # enforce that the entire destination has mass scale too.
                    pass
        for s in range(5):
            zs=sorted(states[m+1,k,s]);states[m+1,k,s]=zs
            eq([(root(m+1,k,s,z),1) for z in zs]+[(scale,-1)])
    print("lift to",m+1,"variables",len(keys),"rows",len(rhs),
          "elapsed",round(monotonic()-start,1),flush=True)

eq([(root(9,0,4,z),126) for z in states[9,0,4] if z[1]],1)
c=np.zeros(len(keys),np.int32)
for k,A,ids in bases:c[ids]=[-252*C(3,k)*pc(int(a)) for a in A]
for s,w in enumerate((252,224,189,144,84)):
    for z in states[9,0,s]:
        c[root(9,0,s,z)]+=C(9,s)*w*z[0]
M=sparse.coo_matrix((np.array(dd,np.int32),(rr,cc)),shape=(len(rhs),len(keys))).tocsr()
b=np.array(rhs,np.int32)
print("matrix",M.shape,M.nnz,flush=True)
res=linprog(c,A_eq=M,b_eq=b,bounds=(0,None),method="highs-ipm",
            options={"time_limit":max(1,270+start-monotonic())})
print(res.message,flush=True)
if res.success:
    print("LP minimum D/t",res.fun,flush=True)
    for lim in (120,10000,1000000):
        y=[Q(float(x)).limit_denominator(lim) for x in res.eqlin.marginals]
        den=lcm(*(x.denominator for x in y))
        if den*max([abs(float(x)) for x in y]+[1])*10**5<2**62 and den*max(abs(c.astype(np.int64)))<2**62:
            d=M.T@np.array([int(a*den) for a in y],np.int64)-den*c.astype(np.int64)
            mx=int(d.max())
        else:
            d=[-Q(int(i)) for i in c]
            for i,j,w in zip(rr,cc,dd):
                if y[i]:d[j]+=w*y[i]
            mx=max(d)
        if mx<=0:
            print("certified uniform D/t bound",y[-1],"denominator",den,"max exact residual",mx)
            break
    else:print("dual not certified")
```
