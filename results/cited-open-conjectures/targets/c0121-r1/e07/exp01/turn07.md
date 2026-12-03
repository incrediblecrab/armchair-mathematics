```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd
from random import Random
from time import monotonic
import numpy as np

# Stress the marked wings where the thin-array midpoint test failed.
# Raising a marked peripheral power gives many possible right-projection
# counts, not just a bit. Choose wing fibers where little or no common
# coordinate binomial can be removed. Still sum over ALL configurations.
rng = Random(710924)
@cache
def bn(n):
    return tuple(comb(n,k) for k in range(n+1))

def setup(d,mask,r,p):
    m=tuple(p[i] if mask>>i&1 else 0 for i in range(4))
    u=tuple(p[i]-m[i] for i in range(4))
    n=tuple(x+y for x,y in zip((1,r[0],1,r[1]),m))
    D=tuple(n[i]+n[i-1]+r[2]*(i%2==d) for i in range(4))
    return m,u,n,D

def fiber(d,mask,r,p,K):
    m,u,n,D=setup(d,mask,r,p); c=r[2]
    s=tuple(K[i]+D[i-1]-K[i-1] for i in range(4))
    z=(s[0]+s[2]-s[1]-s[3])//2
    assert 2*z==s[0]+s[2]-s[1]-s[3]
    off=tuple(x-y for x,y in zip((0,s[1],s[2]-z-s[1],s[3]-s[2]+z+s[1]),D))
    w=tuple(m[i]-u[i]-K[i] for i in range(4))
    lm=tuple(min(K[i],n[i]) for i in range(4))
    tables=[]; tops=[]
    for i in range(4):
        # Conditional on L source-left projections, choose which of the
        # marked copies went right. The LL destination choices are counted
        # below in H, so this matrix depends only on L and the wing exponent.
        P=np.zeros((lm[i]+1,K[i]+u[i]+2),dtype=object)
        top=[]
        for L in range(lm[i]+1):
            R=n[i]-L; M=m[i]
            for b in range(max(0,R-(n[i]-M)),min(M,R)+1):
                k=K[i]+u[i]-M+b
                assert k>=0
                v=comb(M,b)*comb(n[i]-M,R-b)
                for t,B in enumerate(bn(k)): P[L,t]+=v*B
            top.append(int(np.flatnonzero(P[L])[-1]))
        tables.append(P); tops.append(top)
    ls=[]; hs=[]; weights=[]
    e=(d+2)%4
    for L in product(*(range(v+1) for v in lm)):
        # E[i] is the number of destination-left projections into wing i,
        # before subtracting those contributed by the central chord there.
        E=[K[i]-L[i] for i in range(4)]
        if any(E[i]>L[i-1] for i in range(1-d,4,2)): continue
        fixed=comb(L[-d],E[1-d])*comb(L[2-d],E[3-d])
        H=Counter()
        for a in range(max(0,E[d]-L[d-1]),min(c,E[d])+1):
            for b in range(max(0,E[e]-L[e-1]),min(c,E[e])+1):
                Y=E.copy(); Y[d]-=a; Y[e]-=b
                v=fixed*comb(L[d-1],Y[d])*comb(L[e-1],Y[e])*comb(c,a)
                for ll in range(max(0,a+b-c),min(a,b)+1):
                    h=Y[1]+n[3]-L[3]+(a-ll if d else 0)
                    j=L[1]-Y[2]+L[3]-Y[0]+(ll if d else c-a-b+ll)
                    mult=v*comb(a,ll)*comb(c-a,b-ll)
                    for t,B in enumerate(bn(j)): H[h+t]+=mult*B
        for h,v in H.items():
            ls.append(L); hs.append(h); weights.append(v)
    assert hs
    L=np.array(ls,dtype=int).T
    h=np.array(hs,dtype=int); V=np.array(weights,dtype=object)
    return z,w,off,tables,tops,L,h,V

def fullrow(data,j,alpha):
    z,w,off,T,_,L,h,V=data
    C=V.copy()
    for i in range(4):
        if i==j: continue
        t=alpha[i]-off[i]-(-1)**i*h
        idx=np.where((t>=0)&(t<T[i].shape[1]-1),t,T[i].shape[1]-1)
        C*=T[i][L[i],idx]
    ok=np.flatnonzero(C)
    # First sum complete weights at each (h,L_j), THEN restore the
    # j-th wing polynomial and collect coincident Laurent exponents.
    R=np.zeros((int(h.max())+1,T[j].shape[0]),dtype=object)
    np.add.at(R,(h[ok],L[j,ok]),C[ok])
    S=R@T[j][:,:-1]
    row=Counter()
    for a,t in zip(*np.nonzero(S)):
        row[off[j]+(-1)**j*int(a)+int(t)]+=int(S[a,t])
    assert row
    return min(row),tuple(row[q] for q in range(min(row),max(row)+1))

# Both central orientations, the second involving a marked peripheral.
ref=fiber(0,0,(1,2,4),(1,)*4,(7,2,4,2))
assert fullrow(ref,0,(0,-1,-3,2))==(-6,tuple(450*v for v in bn(9)))
ref=fiber(1,8,(8,4,8),(1,)*4,(5,15,4,7))
assert ref[:2]==(-5,(-6,-16,-5,-6))
q0,row=fullrow(ref,1,(6,0,-2,-3))
assert q0==-13 and len(row)==22 and Fraction(row[11]**2,row[10]*row[12])==Fraction(
    1308057833086591279688,1054999954561327774725)
print("independent Ptolemy reference rows reproduced",flush=True)

def chooseK(d,mask,r,p,style):
    m,u,n,D=setup(d,mask,r,p)
    K=[0]*4
    for i in range(4):
        for _ in range(n[i]):
            # Lower K at marked wings means less compulsory smoothing.
            typ=rng.choice(((0,1,2,2,2,2),(0,1,1,2,2),(0,1,2))[style])
            K[i]+=typ!=2
            K[(i+1)%4]+=typ==0
    for _ in range(r[2]):
        K[d]+=rng.randrange(4)<style+1
        K[(d+2)%4]+=rng.randrange(4)<style+1
    return tuple(K)

jobs=[]
for n in (2,4,8,12):
    p=(n,1,n,n)
    for K in ((2,5,2,3),(n+1,5,n+1,n+2)):
        jobs.append((1,13,(8,1,4),p,K))
routes=list(permutations((1,2,4,8),3))
for cycle in range(6):
    batch=[]
    for d,mask in product(range(2),range(1,16)):
        for _ in range(2):
            r=rng.choice(routes)
            p=tuple(rng.choice((2,4,6,8)) if mask>>i&1 else 1 for i in range(4))
            K=chooseK(d,mask,r,p,cycle%3)
            batch.append((d,mask,r,p,K))
    rng.shuffle(batch); jobs+=batch

stats=Counter(); best=None; failed=None; start=monotonic(); clusters=set()
for d,mask,r,p,K in jobs:
    if monotonic()-start>228: break
    data=fiber(d,mask,r,p,K)
    z,w,off,T,tops,L,h,V=data
    stats["conditioned fibers"]+=1; clusters.add((d,mask))
    m,u,n,D=setup(d,mask,r,p)
    stats["no common binomial on any marked wing"]+=all(K[i]<=m[i] for i in range(4) if m[i])
    stats["max peripheral power"]=max(stats["max peripheral power"],max(p))
    seen=set()
    for rep in range(10):
        ix=rng.randrange(len(h))
        # Sample only the fixed exponents, never the coefficient. Include
        # both extreme wing choices and points well inside the blocks.
        top=[tops[i][L[i,ix]] for i in range(4)]
        A=tuple(off[i]+(-1)**i*int(h[ix])+
                (rng.choice((0,top[i])) if rep%3==0 else
                 rng.getrandbits(top[i]).bit_count() if rep%3==1 else rng.randrange(top[i]+1))
                for i in range(4))
        for j in range(4):
            fixed=A[:j]+(None,)+A[j+1:]
            if fixed in seen: continue
            seen.add(fixed)
            q0,row=fullrow(data,j,A)
            stats["sampled complete Laurent rows"]+=1
            stats["interior positions"]+=max(0,len(row)-2)
            stats["max row length"]=max(stats["max row length"],len(row))
            loc=(d,mask,r,p,K,j,fixed+(z,)+w,q0)
            mode=row.index(max(row))
            if 0 in row or any(row[t]>row[t+1] for t in range(mode)) or any(
                    row[t]<row[t+1] for t in range(mode,len(row)-1)):
                failed=("support or unimodality",loc,row); break
            for t in range(1,len(row)-1):
                a=row[t]**2; b=row[t-1]*row[t+1]
                if a<b:
                    failed=("midpoint deficit",loc,q0+t,row); break
                if best is None or a*best[1]<best[0]*b:
                    best=(a,b,loc,q0+t,row)
            if failed: break
        if failed: break
    if failed: break
print("marked-wing stress test, clusters",len(clusters),dict(stats))
print("failure",failed)
if best:
    a,b,loc,q,row=best; g=gcd(*row)
    print("minimum",Fraction(a,b),"case",loc,"at",q,"full row =",g,"times",tuple(v//g for v in row))
```
