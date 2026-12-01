```python
# Exhaust all restrictions of PG(4,2), hence all simple binary matroids of rank 5.
# Split the 31 points into the 15 nonzero vectors of a hyperplane and its
# 16-point affine complement. Only the complement is reduced modulo symmetry.
from collections import deque,Counter
import numpy as np
from math import comb
import time
start=time.monotonic()
def bits(vs):
    return sum(1<<int(i) for i in vs)
def trans_table(images,n,dtype=np.uint16):
    t=np.zeros(1<<n,dtype=dtype)
    for i,im in enumerate(images):
        t[1<<i:2<<i]=t[:1<<i] | im
    return t
def orbitreps():
    maps=[]
    for i in range(4):
        maps.append([v^(1<<i) for v in range(16)])
    for i in range(4):
        for j in range(4):
            if i!=j:
                maps.append([v^(((v>>i)&1)<<j) for v in range(16)])
    ts=[trans_table([1<<j for j in p],16) for p in maps]
    seen=np.zeros(1<<16,bool);reps=[]
    for b in range(1<<16):
        if seen[b]:continue
        queue=deque([b]);seen[b]=True;n=0
        while queue:
            s=queue.popleft();n+=1
            for t in ts:
                v=int(t[s])
                if not seen[v]:seen[v]=True;queue.append(v)
        reps.append((b,n))
    return reps
def spaces(d):
    # Return ordered nonzero vectors with enumeration induced by a linear basis.
    V=[{frozenset():()}]
    for j in range(1,d+1):
        row={}
        for key,w in V[-1].items():
            for a in range(1,1<<d):
                if a in key:continue
                l=w+(a,)+tuple(a^b for b in w);k=frozenset(l)
                if k not in row:row[k]=l
        V.append(row)
    return [list(z.values()) for z in V]
def lookup(U,n):
    mp={v:1<<j for j,v in enumerate(U)}
    return trans_table([mp.get(i+1,0) for i in range(n)],n)
F=[np.array([[1]],dtype=np.int64)]
for d in range(1,5):
    n=(1<<d)-1;N=1<<n;allU=spaces(d)
    f=np.zeros((N,d+1),np.int64);full=np.ones(N,bool);allids=np.arange(N)
    for j,Us in enumerate(allU[:-1]):
        k=d-j
        for U in Us:
            p=lookup(U,n)
            ff=F[j][p]*(-1)**(k+1)
            for i in range(k+1):f[:,i:i+j+1]+=ff
            if j==d-1:
                mask=bits(i-1 for i in U)
                full&=(allids & (N-1-mask))!=0
    f[~full]=0;F.append(f)
reps=orbitreps();print("affine subset orbits:",len(reps),flush=True)
rows=[]
for j,Us in enumerate(spaces(5)[:-1]):
    k=5-j
    c=np.zeros((len(F[j]),3),np.int64)
    for i in range(3):
        for a in range(max(0,i-k+1),min(j,i)+1):c[:,i]+=(-1)**(k+1)*F[j][:,a]
    for U in Us:
        mp={v:1<<i for i,v in enumerate(U)}
        a=trans_table([mp.get(i,0) for i in range(1,16)],15)
        b=np.array([sum(mp.get(i+16,0) for i in range(16) if v>>i&1) for v,m in reps],np.uint16)
        rows.append((a,b,c))
tested=0;worst=None;minD=None;hist=Counter()
for i,(b,nb) in enumerate(reps):
    coeff=np.zeros((32768,3),np.int64)
    for a,bo,c in rows:coeff+=c[a|bo[i]]
    g0=coeff[:,0];g1=coeff[:,1]-4*g0;g2=coeff[:,2]-6*g0-2*g1
    assert min(g0)>=0
    full=(g0>0)
    if not full.any():continue
    D=g1*g1-4*g0*g2
    assert np.min(D[full])>=0 and min(g1[full])>=0 and min(g2[full])>=0
    tested+=nb*int(sum(full))
    idx=np.flatnonzero(full)
    a=int(idx[np.argmin(D[idx])]);t=tuple(map(int,(D[a],a,b,g0[a],g1[a],g2[a])))
    if minD is None or t<minD:minD=t
    for a in idx[np.argsort((g1[idx]**2/(g0[idx]*g2[idx])))[:1]]:
        z=(int(g1[a])**2,int(g0[a])*int(g2[a]),int(a),b)
        if worst is None or z[0]*worst[1]<worst[0]*z[1]:worst=z
print("spanning labeled subsets covered:",tested,"of",2**31)
print("minimum discriminant, A-mask, B-mask, gamma0, gamma1, gamma2:",minD)
print("smallest discriminant ratio numerator/denominator and masks:",worst)
print("seconds:",round(time.monotonic()-start,1))
```
