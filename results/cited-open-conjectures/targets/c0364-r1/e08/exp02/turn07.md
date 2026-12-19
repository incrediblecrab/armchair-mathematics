```python
import itertools as it
import time
from functools import lru_cache, reduce
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

# Exact projection on the top unit-Weyl facet, now allowing lower-Weyl
# ties. At delta_1=1 and mu_1>mu_2, class p is empty unless gap p of
# lambda is positive. Otherwise deleting row 1 and the sole remaining
# letter 1 gives precisely LR(lambda_tail+e_p,mu_tail;nu_tail).
# Original indices below are 0-based, so p=1,...,7.
#
# Prepending index 0 to a rank-seven Horn triple preserves its LR
# coefficient (the three Schubert partitions acquire a trailing zero).
# Its compressed slack is original slack -1 + [p in lifted I].
# Thus the compressed fiber is nonempty, and its only possible tight
# Horn facets are LOWER Weyls with omitted lambda-index p. For the
# lower Weyl (p,b,c=p+b-7), b>=8-p, a tie requires a positive nu gap
# just above c, AND, if b<7, a positive mu gap just below b. These
# follow by comparing the original lower Weyls at (p-1,b),(p-1,b+1).
start=time.monotonic()
def col(a):return tuple(int(i<a) for i in range(7))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def mask(x):return sum(1<<r for r in range(6) if x[r]>x[r+1])
ps=sorted({add(col(a),col(b)) for a in range(7) for b in range(a+1)})
subs=[list(it.combinations(range(7),h)) for h in range(7)]
dirs={}; records=set()
for a in range(7):
    for b in range(a+1):
        m=add(col(a),col(b)); words=[]
        for C in subs[a]:
            for D in subs[b]:
                if any(c>d for c,d in zip(C,D)):continue
                N=[[0]*7 for _ in range(7)]
                for h in (C,D):
                    for j,r in enumerate(h):N[r][j]+=1
                u=tuple(map(sum,N))
                need=tuple(max(sum(N[r+1][:j+1])-sum(N[r][:j]) for j in range(7))
                           for r in range(6))
                words.append((u,need,tuple(v for row in N for v in row)))
        for x in ps:
            gaps=tuple(x[r]-x[r+1] for r in range(6));first={}
            for u,ds,arr in words:
                if any(v>g for v,g in zip(ds,gaps)):continue
                if u not in first:first[u]=arr;continue
                diff=tuple(v-h for v,h in zip(arr,first[u]))
                z=reduce(gcd,diff)
                if next(h for h in diff if h)<0:z=-z
                d=tuple(h//z for h in diff)
                j=dirs.setdefault(d,1+len(dirs));y=add(x,u)
                k=mask(x)|(mask(m)<<6)|(mask(y)<<12)
                ties=tuple(sum(1<<t for t in range(p)
                               if y[t]==x[p-1]+m[7-p+t]) for p in range(1,8))
                records.add((k,j,ties))

def class_bounds(p,f):
    # At a given boundary face, nonparallel seed differences witness
    # dimension >=2; add the seeds, then embed on sufficiently large
    # scaling. All potentially tight Horn inequalities must vanish on
    # every seed. Fulton and the proved c=2 law give c>=1+min(dim,2).
    A=np.zeros(1<<18,np.int16);B=np.zeros_like(A)
    for k,j,ties in records:
        if f & ~ties[p-1]:continue
        if not A[k]:A[k]=j
        elif A[k]!=j:B[k]=j
    for bit in range(18):
        h=1<<bit;a=A.reshape(-1,2*h);b=B.reshape(-1,2*h)
        for t in (a[:,:h],b[:,:h]):
            aa=a[:,h:];bb=b[:,h:]
            np.copyto(bb,t,where=(bb==0)&(aa!=0)&(aa!=t)&(t!=0))
            np.copyto(aa,t,where=(aa==0)&(t!=0))
    return np.uint8(1)+(A!=0).astype(np.uint8)+(B!=0).astype(np.uint8)

def cost(s):
    k=v=0
    for i in range(7):
        k=0 if s>>i&1 else k+1;v+=k
    return v
cs=np.array(list(map(cost,range(128))))
ix=np.arange(1<<21,dtype=np.int32)
l=ix&127;m=ix>>7&127;v=ix>>14
ok=(cs[l]+cs[m]+cs[v]<=13)&(cs[l]<=9)&(cs[m]<=9)&(cs[v]<=9)
ok &= (((l|m)&1)==0)|((v&1)!=0)
ok &= (((l|m)&1)!=0) # at least one deletion orientation is applicable
ix=ix[ok];l=ix&127;m=ix>>7&127;v=ix>>14
swap=np.searchsorted(ix,m|(l<<7)|(v<<14))
assert np.array_equal(ix[swap],m|(l<<7)|(v<<14))
def compressed(l,p):
    z=l>>1
    if p>1:z=z&~(1<<(p-2))
    if p<7:z=z|(1<<(p-1))
    return z
def face(p,l,m,v):
    f=0
    for t in range(p):
        b=8-p+t
        f=f|((((v>>t)&1)*(((m>>b)&1) if b<7 else 1))<<t)
    return f
generic=class_bounds(1,0)
U=np.zeros((7,len(ix)),np.uint8);G=U.copy()
for p in range(1,8):
    jj=np.flatnonzero(((m&1)!=0)&(((l>>(p-1))&1)!=0))
    key=compressed(l[jj],p)|((m[jj]>>1)<<6)|((v[jj]>>1)<<12)
    ff=face(p,l[jj],m[jj],v[jj])
    G[p-1,jj]=generic[key]
    for f in np.unique(ff):
        take=ff==f
        tab=class_bounds(p,int(f)) if f else generic
        U[p-1,jj[take]]=tab[key[take]]
print("records",len(records),"directions",len(dirs),"ordered supports",len(ix),flush=True)

# For the hard support/face pairs compute additional rational dimension
# witnesses directly. Floating LP is ONLY a proposal generator: check
# every slack and equality on the integer-cleared point, then compute
# the dimension of its fixed-boundary tangent space by exact rank.
n=7;E=np.eye(35,dtype=int);X=E[:7];O=0*X[0]
N=[[E[7+r*(r+1)//2+j] if j<=r else O for j in range(7)] for r in range(7)]
def pref(r,j):return sum((N[s][j] for s in range(r+1)),O)
def shape(r,j):return X[r]+sum(N[r][:j],O)
M=np.array([pref(6,j) for j in range(7)])
Y=np.array([shape(r,7) for r in range(7)])
gap=np.concatenate([s[:-1]-s[1:] for s in (X,M,Y)])
R=np.array([N[r][j] for r in range(7) for j in range(r+1)]
           +[shape(r-1,j)-shape(r,j+1) for r in range(1,7) for j in range(r)]
           +[pref(r-1,j)-pref(r,j+1) for r in range(1,7) for j in range(r)]
           +list(gap))
basis=[]
for r in range(1,6):
    for j in range(1,r+1):
        basis.append(N[r][j]-N[r][0]-N[6][j]+N[6][0])
T=R@np.array(basis).T
assert np.max(np.abs(np.concatenate([X,M,Y])@np.array(basis).T))==0
h=len(R)
aub=np.block([[-R,np.eye(h)]])
counts=Counter()
@lru_cache(None)
def certified(key,p,f):
    eq=[X[-1],M[-1]]+[gap[t] for t in range(18) if not(key>>t&1)]
    eq += [Y[t]-X[p-1]-M[7-p+t] for t in range(p) if f>>t&1]
    eq=np.array(eq)
    lp=linprog(np.r_[np.zeros(35),-np.ones(h)],A_ub=aub,b_ub=np.zeros(h),
               A_eq=np.pad(eq,((0,0),(0,h))),b_eq=np.zeros(len(eq)),
               bounds=[(None,None)]*35+[(0,1)]*h,method="highs")
    if not lp.success:counts["LP unavailable"]+=1;return 1
    q=[Fraction(float(x)).limit_denominator(100000) for x in lp.x[:35]]
    den=lcm(*(x.denominator for x in q))
    point=np.array([int(x*den) for x in q],dtype=object)
    s=R@point
    if np.min(s)<0 or any(eq@point):
        counts["rational check failed"]+=1;return 1
    tight=T[np.array(s==0,dtype=bool)]
    tight=tight[np.any(tight!=0,axis=1)]
    dim=15-(Matrix(tight.tolist()).rank() if len(tight) else 0)
    counts["exact witnesses"]+=1
    return min(3,dim+1)

def sym(a):return np.maximum(a,a[swap])
def summary():
    gs=G.sum(axis=0,dtype=np.int16);us=U.sum(axis=0,dtype=np.int16)
    # One lower unit facet can damage only the one class for its
    # omitted lambda index p in this deletion orientation.
    one=gs-(G.astype(np.int16)-U).clip(min=0).max(axis=0)
    return [sym(x) for x in (us,one,gs)]
def hist(t):return sorted(Counter(np.minimum(t,4).tolist()).items())
print("before LP, class-sum histograms [arbitrary lower ties, at most one, none]",
      [hist(t) for t in summary()],flush=True)

def improve(indices,allowties):
    for idx in indices:
        for i in (int(idx),int(swap[idx])):
            a,b,c=int(l[i]),int(m[i]),int(v[i])
            if not b&1:continue
            table=U if allowties else G
            if int(table[:,i].sum())>=4:break
            for p in range(1,8):
                if not a>>(p-1)&1 or table[p-1,i]>=3:continue
                k=compressed(a,p)|((b>>1)<<6)|((c>>1)<<12)
                f=face(p,a,b,c) if allowties else 0
                lb=certified(k,p if f else 1,f)
                table[p-1,i]=max(int(table[p-1,i]),lb)
                if allowties:G[p-1,i]=max(int(G[p-1,i]),lb)
                if int(table[:,i].sum())>=4:break
            if int(table[:,i].sum())>=4:break
        if time.monotonic()-start>235:break

anytie,one,none=summary()
improve(np.flatnonzero((none<4)&(ix<=ix[swap])),False)
print("after exact generic-face LP",hist(summary()[2]),dict(counts),flush=True)
# Prioritize ALL two-class supports, then the three-class ones. A budget
# stop affects only the count of certificates, never their validity.
occ=sym((G!=0).sum(axis=0))
anytie=summary()[0]
remaining=np.flatnonzero((anytie<4)&(ix<=ix[swap]))
improve(remaining[np.argsort(occ[remaining],kind="stable")],True)
allbd=summary()
print("final class-sum histograms [arbitrary lower ties, at most one, none]",
      [hist(t) for t in allbd],dict(counts),flush=True)
for k in (2,3):
    q=occ==k
    print("at most",k,"occupied in best orientation (exactly",k,")",int(q.sum()),
          "uncertified",[(t[q]<4).sum().item() for t in allbd])
for t in allbd:
    low=np.flatnonzero(t<4)
    if len(low):
        i=int(low[0]);print("residual support (not a candidate)",int(l[i]),int(m[i]),int(v[i]),
                             "class bounds",U[:,i].tolist(),G[:,i].tolist())
```
