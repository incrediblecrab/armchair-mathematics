```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import Counter
import numpy as np

def polymatroid(k,c):
    return [k*(0 if not s else 2 if s.bit_count()==1 else
               3 if s.bit_count()==2 and s!=12 else 4)
            +sum(c[i] for i in range(4) if s>>i&1) for s in range(16)]

def flat_grid(k,c,m):
    p=polymatroid(k,c)
    shape=tuple(h+1 for h in m)
    g=np.indices(shape,dtype=np.int16)
    r=np.full(shape,p[15],dtype=np.int16)
    for s in range(16):
        r=np.minimum(r,p[s]+sum((g[i] for i in range(4) if not (s>>i&1)),0))
    flat=r<p[15]
    for i in range(4):
        a,b=[slice(None)]*4,[slice(None)]*4
        a[i],b[i]=slice(None,-1),slice(1,None)
        flat[tuple(a)] &= r[tuple(a)]<r[tuple(b)]
    return r,flat

# Independent direct inversion: use actual, uncompressed occupancies.
# An entry of the orbit matrix M=Z^{-1} equals N_ab times mu(a,b).
def direct(k,c,e,R):
    m=tuple(2*k+v+w for v,w in zip(c,e))
    r,flat=flat_grid(k,c,m)
    types=[(int(r[tuple(a)]),tuple(map(int,a))) for a in np.argwhere(flat & (r<R))]
    types.sort()
    types.append((R,m))
    n=len(types)
    below=[[] for _ in types]
    above=[[] for _ in types]
    for b,(rb,B) in enumerate(types):
        for a,(ra,A) in enumerate(types[:b]):
            if ra<rb and all(s<=t for s,t in zip(A,B)):
                z=prod(comb(h-s,t-s) for h,s,t in zip(m,A,B))
                below[b].append((a,z))
                above[a].append(b)
    H=[None]*n
    H[-1]=[1]
    for a in reversed(range(n-1)):
        ra=types[a][0]
        ha=[0]*(R-ra)
        mu={a:1}
        for b in above[a]:
            j=types[b][0]-ra
            q=[0]*(j+1)
            for w,z in below[b]:
                if w in mu:
                    q[types[w][0]-ra]+=mu[w]*z
            mu[b]=q[j]=-sum(q)
            # q is the aggregated reversed characteristic polynomial.
            # Divide (-1)^j q by x-1, and multiply by H[b].
            partial=0
            for i,v in enumerate(q[:-1]):
                partial+=v
                u=(-1 if j%2==0 else 1)*partial
                for l,h in enumerate(H[b]):
                    ha[i+l]+=u*h
        H[a]=ha
    return H[0]

def zeta(A,cap):
    for axis,h in enumerate(cap):
        B=A.swapaxes(0,axis)
        C=B.copy()
        C[h:]+=B[:h]
        for j in range(1,h):
            for i in range(j):
                C[j]+=comb(j,i)*B[i]
        A=C.swapaxes(0,axis)
    return A

def newton(A,cap):
    for axis,h in enumerate(cap):
        B=A.swapaxes(0,axis)
        C=B.copy()
        for d in range(1,h):
            C[:-d]+=comb(h,d)*B[d:]
        A=C.swapaxes(0,axis)
    return A

def unpack(A,bits,R):
    B=1<<bits
    f=[]
    while len(f)<R:
        d=((A+B//2)&(B-1))-B//2
        f.append(d)
        A=(A-d)>>bits
    assert np.all(A==0) and all(np.array_equal(a,b) for a,b in zip(f,reversed(f)))
    return f

# Keep all dyadic probes that give one strict sign simultaneously for
# every nonzero Newton coefficient polynomial in every class at that rank.
probes={}
ends={}
classes=Counter()
labeled=Counter()
terms=Counter()
anchors={}
def record(k,c,cap,R,Q,bits):
    mask=(Q!=0).ravel()
    assert mask[0]
    f=unpack(Q.ravel()[mask],bits,R)
    g=[]
    d=R-1
    for i in range(d//2+1):
        g.append(f[i]-sum((comb(d-2*j,i-j)*g[j] for j in range(i)),0))
    if (k,c,R) in [(1,(0,0,0,0),4),(2,(0,2,1,2),13)]:
        e=(0,0,0,0) if k==1 else (3,0,2,1)
        w=np.array([prod(comb(v,t) if t<=v else 0 for t,v in zip(a,e))
                    for a in np.ndindex(cap)],dtype=object)[mask]
        anchors[k]=[int(np.dot(w,fi)) for fi in f]
    ends[R]=min(ends.get(R,10**100),min(g[0]),min(g[-1]))
    assert ends[R]>0
    P=probes.setdefault(R,{i:None for i in range(-R-3,7)})
    for i in list(P):
        y=g[-1]
        for j,a in enumerate(g[-2::-1],1):
            y=(a-(y<<i)) if i>=0 else ((a<<(-i*j))-y)
        lo,hi=int(min(y)),int(max(y))
        s=1 if lo>0 else -1 if hi<0 else 0
        if not s or (P[i] is not None and P[i][0]!=s):
            del P[i]
        else:
            margin=lo if s==1 else -hi
            P[i]=(s,margin if P[i] is None else min(P[i][1],margin))
    classes[k,R]+=1
    labeled[k,R]+=(1+(c[0]!=c[1]))*(1+(c[2]!=c[3]))
    terms[k,R]+=int(mask.sum())

def audit(k,c):
    cap=tuple(2*k+v for v in c)
    Rmax=4*k+sum(c)
    r,flat=flat_grid(k,c,cap)
    ix=np.ix_(*(list(range(h))+[h]*h for h in cap))
    layers=np.where(flat,r,-1)[ix]
    bits=8+sum(cap)+Rmax*(2+(2*sum(cap)).bit_length())
    top=tuple(slice(h,2*h) for h in cap)
    A=np.zeros(layers.shape,dtype=object)
    A[(0,)*4]=1
    S=zeta(A,cap)
    H=S.copy()
    for R in range(1,Rmax+1):
        if R>3*k:
            record(k,c,cap,R,newton(H[top],cap),bits)
        if R<Rmax:
            F=(H<<bits)+S
            Z=zeta(np.where(layers==R,F,0),cap)
            S,H=Z-S,Z-F

pairs=list(combinations_with_replacement(range(3),2))
for k in (1,2,3):
    for a,b in product(pairs,repeat=2):
        audit(k,a+b)
    print("k, orbit classes (c,R), labeled classes, total nonzero Newton terms:",
          k,*[sum(v for (kk,r),v in counter.items() if kk==k)
              for counter in (classes,labeled,terms)],flush=True)

for R in sorted(probes):
    h=(R-1)//2
    P=probes[R]
    selected=[]
    for i in sorted(P):
        if len(selected)<h-1 and P[i][0]==(-1)**(1+len(selected)):
            selected.append(i)
    assert len(selected)==h-1,(R,P)
    print("R, common probe exponents (t=-2^i), minimum scaled interior margins, endpoint bound:",
          R,selected,[P[i][1] for i in selected],ends[R],flush=True)

for k,c,e,R in [(1,(0,0,0,0),(0,0,0,0),4),(2,(0,2,1,2),(3,0,2,1),13)]:
    f=direct(k,c,e,R)
    assert f==anchors[k]
    print("independent Mobius inversion verified: k,c,e,R,H =",k,c,e,R,f,flush=True)
```
