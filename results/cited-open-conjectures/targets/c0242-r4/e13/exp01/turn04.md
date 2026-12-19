```python
from math import gcd
from collections import defaultdict, Counter
from bisect import bisect_right
from itertools import accumulate
import numpy as np
from sympy import primerange

n,H=8194,4097
P=list(map(int,primerange(H+1,n+1)))
ranges="202-206 406-410 784-786 912-916 1248-1252 1674-1678 2214-2216 2416-2420 2556 2572-2578 2638 3048-3050"
todo=[]
for s in ranges.split():
    a,*t=map(int,s.split('-'))
    todo.extend(range(a,(t or [a])[0]+1))
assert len(todo)==48

# Keep one more bit of both symmetric shifted rows and the antisymmetric
# row. For these depths the quarter ties never fall inside the short
# windows below; relaxing ties in a suffix can only enlarge its lattice.
Q=4096
B=[1]
for k in range(H):
    B.append(B[-1]*(n-k)//(k+1))
R={}
z=1
for k in range(8193):
    if k%4==0: R[k]=z%Q
    if k<8192: z=z*(8192-k)//(k+1)
assert all(13-((k&-k).bit_length()-1)<12 for k in R if 0<k<8192)

def adjoin(L,a,b):
    g,h,l=L
    z=gcd(g,a)
    c,t=g//z,a//z
    ell=gcd(l,c*b-t*h)
    v=pow(t,-1,c) if c!=1 else 0
    return (z,(((1-v*t)//c)*h+v*b)%ell,ell)

A=[]; O=[]; U=[]; V=[]; W=[]
for k in range(H+1):
    a=B[k]*(-1 if k&1 else 1); x=H-k
    A.append((a,a*x*x))
    O.append((a*x,a*x**3))
    U.append(R.get(k-1,0))
    V.append(R.get(k,0)+R.get(k-2,0))
    W.append(R.get(k,0)-R.get(k-2,0))

def suffix(C):
    a,b=C[4095]
    c,t=C[4094]
    # Two innermost genuinely variable shells span this rank-two lattice.
    det=abs(a*t-b*c)
    L=[None]*4095
    L[4094]=adjoin((abs(a),b*(1 if a>0 else -1),det),c,t)
    for k in range(4093,-1,-1):
        L[k]=adjoin(L[k+1],*C[k])
    return L

LE,LO=suffix(A),suffix(O)
DG=[(Q,Q,Q)]*4097
for k in range(4095,-1,-1):
    DG[k]=tuple(gcd(x,y) for x,y in zip(DG[k+1],(U[k],V[k],W[k])))

def projected(C,L,d,e):
    g,h,l=L[d]
    G,H1,L1=L[e]
    D,E=G//g,L1//l
    assert (H1-D*h)%l==0
    s=((H1-D*h)//l)%E
    f=gcd(D,s); J=D//f*E
    vals=[[],[]]
    for a,b in C[d:e]:
        x=a//g; y=(b-x*h)//l
        assert x*g==a and h*x+y*l==b
        vals[0].append(x%D)
        vals[1].append(((D*y-s*x)//f)%J)
    return [(D,vals[0]),(J,vals[1])]

def keys(cols,base,odd=False):
    key=np.int64(0)
    for M,cs in cols:
        if M==1: continue
        assert M<2**49
        r=np.zeros(1,dtype=np.int64)
        for c in cs:
            if odd: r=np.concatenate((r,(r+c)%M,(r-c)%M))
            else: r=np.concatenate((r,(r+c)%M,(r+2*c)%M))
        if base:
            key=(key*M+r) if not isinstance(key,list) else key
        else:
            if isinstance(key,np.int64): key=np.ones(len(r),dtype=bool)
            key &= r==0
    if not base and isinstance(key,np.int64):
        key=np.ones(3**len(cols[0][1]),dtype=bool)
    return key

def unpack(ids,w):
    X=np.empty((len(ids),w),np.uint8)
    for j in range(w):
        ids,X[:,j]=np.divmod(ids,3)
    return X

# Enumerate all T in {-1,0,1} on a short prefix. Retain a singleton
# shell mask iff *some* orientation meets both odd suffix-lattice tests
# and the antisymmetric dyadic test. The sign convention for W can be
# reversed globally without changing its zero condition.
def seed(d,e):
    w=e-d
    oc=projected(O,LO,d,e)+[(DG[e][2],W[d:e])]
    ec=projected(A,LE,d,e)+[(DG[e][0],U[d:e]),(DG[e][1],V[d:e])]
    T=keys(oc,False,True)
    allowed=np.zeros(1<<w,dtype=bool)
    weights=1<<np.arange(w,dtype=np.int64)
    for ids in np.array_split(np.flatnonzero(T),max(1,int(T.sum())//60000)):
        allowed[(unpack(ids,w)!=0)@weights]=True
    good=np.flatnonzero(keys(ec,False))
    good=good[good%3!=0]
    count=0
    for ids in np.array_split(good,max(1,len(good)//60000)):
        count+=int(np.sum(allowed[(unpack(ids,w)==1)@weights]))
    return count

groups=defaultdict(list)
for d in todo: groups[bisect_right(P,n-d)-1].append(d)
left=[]
for pi,ds in groups.items():
    p=P[pi]; end=n-p+1
    print("group",ds[0],"upcoming (prime,width):",[(P[pi-j],end-ds[0] if j==0 else P[pi-j+1]-P[pi-j]) for j in range(5)])
    for d in ds:
        choices=[]
        for w in range(1,min(13,end-d)+1):
            e=d+w
            ge=(LE[e][0]//LE[d][0])*(LE[e][2]//LE[d][2])
            go=(LO[e][0]//LO[d][0])*(LO[e][2]//LO[d][2])
            ge*=DG[e][0]//DG[d][0]*(DG[e][1]//DG[d][1])
            go*=DG[e][2]//DG[d][2]
            # Score affects only which exact test is attempted.
            ratio=min(1.,1/ge)*min(1.,(4/3)**w/go+(2/3)**w)
            choices.append((ratio,w))
        best=min(choices)[1]
        count=seed(d,d+best)
        if count: left.append(d)
        print("  depth,seed width,valid shell prefixes,unfiltered:",d,best,count,2*3**(best-1))
print("still unresolved:",left)
```
