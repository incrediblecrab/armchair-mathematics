```python
# Use actual hyperplane containment to identify spanning subsets.
# The formal rank-5 recurrence evaluated on the *empty* restriction has
# positive constant term too, so selecting by g0>0 was not a valid rank test.
from collections import deque
from math import comb
import numpy as np
import time
start=time.monotonic()
def tab(images):
    n=len(images);a=np.zeros(1<<n,np.uint16)
    for i,b in enumerate(images):a[1<<i:2<<i]=a[:1<<i]|b
    return a
def orbits():
    maps=[[v^(1<<i) for v in range(16)] for i in range(4)]
    maps += [[v^(((v>>i)&1)<<j) for v in range(16)] for i in range(4) for j in range(4) if j!=i]
    tabs=[tab([1<<j for j in f]) for f in maps]
    seen=bytearray(65536);reps=[]
    for b in range(65536):
        if seen[b]:continue
        queue=deque([b]);seen[b]=1;cnt=0
        while queue:
            s=queue.popleft();cnt+=1
            for t in tabs:
                v=int(t[s])
                if not seen[v]:seen[v]=1;queue.append(v)
        reps.append((b,cnt))
    return reps
def spaces(d):
    rows=[[()]]
    for j in range(1,d+1):
        nextrow={}
        for w in rows[-1]:
            for a in range(1,1<<d):
                if a in w:continue
                l=w+(a,)+tuple(a^b for b in w);k=frozenset(l)
                if k not in nextrow:nextrow[k]=l
        rows.append(list(nextrow.values()))
    return rows
def bits(vs):return sum(1<<i for i in vs)
F=[np.array([[1]],np.int64)]
for d in range(1,5):
    n=(1<<d)-1;N=1<<n;ind=np.arange(N);f=np.zeros((N,d+1),np.int64);full=np.ones(N,bool)
    for j,Us in enumerate(spaces(d)[:-1]):
        k=d-j
        for U in Us:
            mp={v:1<<i for i,v in enumerate(U)}
            ff=F[j][tab([mp.get(i+1,0) for i in range(n)])]*(-1)**(k+1)
            for i in range(k+1):f[:,i:i+j+1]+=ff
            if j==d-1:full&=(ind & ((N-1)^bits(i-1 for i in U)))!=0
    f[~full]=0;F.append(f)
reps=orbits();rows=[];hyper=[]
for j,Us in enumerate(spaces(5)[:-1]):
    k=5-j;c=np.zeros((len(F[j]),3),np.int64)
    for i in range(3):
        for a in range(max(0,i-k+1),min(j,i)+1):c[:,i]+=(-1)**(k+1)*F[j][:,a]
    for U in Us:
        mp={v:1<<i for i,v in enumerate(U)}
        a=tab([mp.get(i,0) for i in range(1,16)])
        b=np.array([sum(mp.get(i+16,0) for i in range(16) if v>>i&1) for v,m in reps],np.uint16)
        rows.append((a,b,c))
        if j==4:hyper.append((32767^bits(v-1 for v in U if v<16),65535^bits(v-16 for v in U if v>=16)))
ids=np.arange(32768);tested=0;minD=None;worst=None;maxg=[0]*3
for i,(b,nb) in enumerate(reps):
    coeff=np.zeros((32768,3),np.int64)
    for a,bo,c in rows:coeff+=c[a|bo[i]]
    g0=coeff[:,0];g1=coeff[:,1]-4*g0;g2=coeff[:,2]-6*g0-2*g1
    full=np.ones(32768,bool)
    for u,v in hyper:
        if not b&v:full&=(ids&u)!=0
    if not full.any():continue
    M=[int(max(abs(g[full]))) for g in (g0,g1,g2)]
    assert M[1]**2+4*M[0]*M[2]<2**63
    maxg=list(map(max,zip(maxg,M)))
    D=g1*g1-4*g0*g2
    bad=np.flatnonzero(full & ((D<0)|(g0<=0)|(g1<=0)|(g2<=0)))
    if len(bad):
        a=int(bad[0]);print("Failed at spanning masks",a,b,"H low",coeff[a],"gamma",g0[a],g1[a],g2[a],"D",D[a]);break
    tested+=nb*int(full.sum());ix=np.flatnonzero(full);a=int(ix[np.argmin(D[ix])])
    t=tuple(map(int,(D[a],a,b,g0[a],g1[a],g2[a])))
    if minD is None or t<minD:minD=t
    for a in ix[np.argsort((g1[ix]**2/(g0[ix]*g2[ix])))[:1]]:
        z=(int(g1[a])**2,int(g0[a])*int(g2[a]),int(a),b)
        if worst is None or z[0]*worst[1]<worst[0]*z[1]:worst=z
else:
    def gb(n,j):
        if j==0 or j==n:return 1
        return gb(n-1,j-1)+2**j*gb(n-1,j)
    expected=sum(gb(5,i)*(-1)**(5-i)*2**(comb(5-i,2)+(2**i-1)) for i in range(6))
    assert tested==expected
    print("All rank-five binary matroids covered:",tested,"labeled spanning subsets;",len(reps),"affine subset orbits.")
    print("minimum D and witness masks and gamma:",minD,"coefficient maxima",maxg)
    print("worst ratio and witness masks",worst,"seconds",round(time.monotonic()-start,1))
```
