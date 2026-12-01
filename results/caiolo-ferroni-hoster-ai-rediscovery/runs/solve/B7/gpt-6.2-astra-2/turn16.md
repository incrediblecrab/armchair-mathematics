```python
# Exhaustive search, not random sampling: every simple binary matroid of
# rank five is a restriction of PG(4,2). Split the 31 points at a fixed
# hyperplane into 15 projective and 16 affine points. Quotient by a subgroup
# preserving that hyperplane, so this covers every restriction, possibly
# with repetitions up to isomorphism.
import numpy as np, math, time
from itertools import product
from scipy.sparse import csr_matrix
t0=time.monotonic()
def imgs(vs):
    z=[0]
    for v in vs:z+= [v^u for u in z]
    return z
G=np.array([imgs((a,b,c,d))
            for a in range(1,16) for b in range(1,16) if b!=a
            for c in range(1,16) if c not in (a,b,a^b)
            for d in range(1,16) if d not in imgs((a,b,c))],dtype=np.int32)
assert len(G)==20160
def table(perms):
    t=np.zeros((len(perms),1<<perms.shape[1]),np.int32)
    for i,vs in enumerate(perms.T):
        t[:,1<<i:2<<i]=t[:,:1<<i]+(1<<vs[:,None])
    return t
def transform(perms,values):
    a=table(perms[:,:8]);b=table(perms[:,8:])
    return a[:,values&255]+b[:,values>>8]
# Lower orbit plus stabilizer found by applying all 20160 linear maps to
# the particular lower mask; above the plane translations are free to act.
left=table(G[:,1:9]-1);right=table(G[:,9:]-1)
tr=transform(np.array([np.arange(16)^v for v in range(16)]),np.arange(65536)).min(axis=0)
ar=np.where(tr==np.arange(65536))[0]
seen=np.zeros(32768,bool);configs=[];lower_count=0
for L in range(32768):
    if seen[L]:continue
    orbit=left[:,L&255]+right[:,L>>8];seen[orbit]=1
    stab=G[orbit==L];lower_count+=1
    lowest=ar.copy()
    for i in range(0,len(stab),64):
        lowest=np.minimum(lowest,tr[transform(stab[i:i+64],ar)].min(axis=0))
    configs.extend(int(L)+(int(A)<<15) for A in ar[ar==lowest])
print("lower orbits, configurations:",lower_count,len(configs),flush=True)

# Subspaces encoded by point masks (v=1,...,31 corresponds to bit v-1).
def close(mask,v):
    out=mask|1<<(v-1)
    while mask:
        lo=mask&-mask;mask-=lo
        out|=1<<((lo.bit_length()^v)-1)
    return out
spaces=[[0]]
for d in range(5):
    spaces.append(sorted({close(W,v) for W in spaces[-1] for v in range(1,32)
                          if not W&(1<<(v-1))}))
assert list(map(len,spaces))==[1,31,155,155,31,1]
sp=[np.array(s,np.int64) for s in spaces]
inc={(j,k):csr_matrix(((sp[j][:,None]&sp[k])==sp[k]).astype(np.int64))
     for j in range(1,6) for k in range(j)}
# W is a flat of rank j in the restriction iff selected points in W
# span W; equivalently no hyperplane of W contains all of those points.
diff={}
for j in range(1,6):
    row,col=inc[j,j-1].nonzero()
    diff[j]=(sp[j][row]^sp[j-1][col]).reshape(len(sp[j]),-1)
def fib(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
inputs=np.array(configs,np.int64)
tested=0;worst=(1000000,None);mindisc=None;found=False
for st in range(0,len(inputs),80):
    M=inputs[st:st+80];n=len(M)
    F={0:[np.ones((1,n),np.int64)]}
    for j in range(1,6):
        active=((diff[j][:,:,None]&M)!=0).all(axis=1)
        res=[np.zeros((len(sp[j]),n),np.int64) for _ in range((j if j<5 else j-1)//2+1)]
        for k in range(j):
            d=j-k
            for i,z in enumerate(F[k]):
                count=inc[j,k]@z
                for l,y in enumerate(fib(d if j<5 else d-1)):
                    res[i+l]+=(-1)**(d+1)*y*count
        F[j]=[p*active for p in res]
    for m,a,b,c in zip(M,*[p[0] for p in F[5]]):
        if not a:continue
        a,b,c=map(int,(a,b,c));dis=b*b-4*a*c;tested+=1
        if mindisc is None or dis<mindisc:mindisc=dis
        if b*b/(4*a*c)<worst[0]:worst=(b*b/(4*a*c),(int(m),a,b,c))
        if dis<0:
            print("FOUND: binary point mask, gamma:",int(m),a,b,c,flush=True)
            found=True;break
    if found:break
print("rank-five configurations tested, minimum exact discriminant, smallest ratio, seconds:",
      tested,mindisc,worst,round(time.monotonic()-t0))
```
