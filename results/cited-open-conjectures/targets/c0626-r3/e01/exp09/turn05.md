```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np
import networkx as nx
from scipy.optimize import milp, Bounds, LinearConstraint

start = time.monotonic()
def margins(m):
    def rec(j,t,p):
        if not j:
            if not t: yield p
            return
        for d in range(-(t//9),t//9+1):
            a,b=max(9*d,0),max(-9*d,0)
            for x in range((t-a-b)//2+1):
                yield from rec(j-1,t-a-b-2*x,p+(a+x,b+x))
    return np.array(sorted(rec(m,45,()),key=lambda x:(max(x),sum(y*y for y in x),x)),dtype=np.int16)
R,C=margins(2),margins(3)
subs=sorted(range(1,63),key=lambda s:(min(s.bit_count(),6-s.bit_count()),s))
P=np.array([[(s>>j)&1 for j in range(6)] for s in subs],dtype=np.int16)
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
cm=[[pack(r<=i) for i in range(46)] for r in P@C.T]
sing=[subs.index(1<<j) for j in range(6)]
full=(1<<len(C))-1
def query(M):
    r=M.sum(1); c=M.sum(0)
    z=full
    for j in range(6): z &= cm[sing[j]][min(int(c[j]),45)]
    if not z: return None
    rows=R[(R<=r).all(1)]
    caps=np.minimum(rows[:,:,None],M@P.T).sum(1,dtype=np.int16)
    for i,rr in enumerate(caps.tolist()):
        zz=z
        for tab,x in zip(cm,rr):
            zz &= tab[x]
            if not zz: break
        if zz: return rows[i], C[(zz&-zz).bit_length()-1]
    return None

def flow(M,rc):
    r,c=rc
    g=nx.DiGraph()
    for i in range(4): g.add_edge(10,i,capacity=int(r[i]))
    for j in range(6): g.add_edge(j+4,11,capacity=int(c[j]))
    for i,j in zip(*M.nonzero()): g.add_edge(int(i),int(j)+4,capacity=int(M[i,j]))
    f,dd=nx.maximum_flow(g,10,11)
    assert f==45
    X=np.array([[dd[i].get(4+j,0) for j in range(6)] for i in range(4)],dtype=np.int16)
    assert (X<=M).all() and (X.sum(1)==r).all() and (X.sum(0)==c).all()
    return X

F=np.zeros((5,24),dtype=np.int16)
for j in range(24):
    i,k=divmod(j,6)
    F[i//2,j]=1-2*(i%2)
    F[2+k//2,j]=1-2*(k%2)

# A parametric certificate for q=9+18t is X+tY. Only the five
# signed coordinate sums, not the individual margins, must scale.
def verified(cells,X,Y,H,K):
    A=F[:,cells]
    return (np.all(X>=0) and np.all(Y>=0) and np.all(X<=H) and np.all(Y<=K)
            and X.sum()==45 and Y.sum()==90 and np.all((A@X)%9==0)
            and np.array_equal(A@Y,2*(A@X)))
def affine(cells,H,K):
    n=len(cells); A=F[:,cells]
    E=np.zeros((12,2*n+5))
    E[0,:n]=1; E[1,n:2*n]=1
    E[2:7,:n]=A; E[2:7,2*n:]=-9*np.eye(5)
    E[7:,n:2*n]=A; E[7:,2*n:]=-18*np.eye(5)
    rhs=np.r_[45,90,np.zeros(10)]
    res=milp(np.zeros(2*n+5),integrality=np.ones(2*n+5),
             bounds=Bounds(np.r_[np.zeros(2*n),[-5]*5],np.r_[H,K,[5]*5]),
             constraints=LinearConstraint(E,rhs,rhs),options={'time_limit':1.5})
    if res.x is None: return None
    X,Y=np.rint(res.x[:2*n]).astype(int).reshape(2,n)
    assert verified(cells,X,Y,H,K)
    return X,Y

def signed(m):
    return [tuple(2*i+(((s>>j)&1)^b) for j,i in enumerate(p) for b in (0,1))
            for p in it.permutations(range(m)) for s in range(1<<m)]
acts=list(it.product(signed(2),signed(3)))
lut=np.empty((4,64,len(acts)),dtype=np.uint32)
for k,(u,v) in enumerate(acts):
    cc=np.array([sum(((s>>j)&1)<<v[j] for j in range(6)) for s in range(64)],dtype=np.uint32)
    for i in range(4): lut[i,:,k]=cc<<(6*u[i])
def orbit(n):
    return lut[0,n&63]|lut[1,(n>>6)&63]|lut[2,(n>>12)&63]|lut[3,n>>18]

core=0xc372c
oldfail=[0,1,6,7,14,15,16,17,20,21,22,23]
vertex_solved=0
for j in oldfail:
    cells=np.array(sorted([i for i in range(24) if core>>i&1]+[j]))
    H=np.where(cells==j,5,8); K=np.where(cells==j,0,18)
    w=affine(cells,H,K)
    if w is not None:
        vertex_solved+=1
        if j==0:
            print("exceptional vertex example; cell indices, X, Y:",
                  cells.tolist(),w[0].tolist(),w[1].tolist(),flush=True)
    else: print("no verified vertex lift:",j,flush=True)
print("remaining marked-core positions with verified all-q lift:",vertex_solved,"of 12",flush=True)

# For EVERY 11-cell support and q >= 9, write
# M_i=q-1-(q-6)s_i, with s_i>=0 and sum s_i=1.
# Pick d_i >= max(0,ceil(9s_i)-1) of sum 8, possible since the
# sum of the initial integers is strictly less than 9. Then
# M_i >= (q/9)(8-d_i)+ceil((2d_i-1)/3).
pairs=sorted((i<<6)|j for i in range(64) for j in range(i,64))
seen=np.zeros(1<<24,dtype=np.bool_)
levels=[[] for _ in range(12)]
for i,hi in enumerate(pairs):
    for lo in pairs[i:]:
        n=(hi<<12)|lo
        if n.bit_count()<=11 and not seen[n]:
            o=np.unique(orbit(n)); seen[o]=True
            levels[n.bit_count()].append((n,len(o)))
del seen
sh=np.arange(24,dtype=np.uint32)
b=np.full(1<<24,9,dtype=np.uint8)
for k in range(6,12):
    for n,size in levels[k]:
        lo=(45+k-1)//k-1
        hi=int(b[[n^(1<<j) for j in range(24) if n>>j&1]].min())
        if hi-lo>1:
            B=((n>>sh)&1).astype(np.int16).reshape(4,6)
            while hi-lo>1:
                mid=(lo+hi)//2
                if query(mid*B) is not None: hi=mid
                else: lo=mid
        b[orbit(n)]=hi

D=np.array([np.bincount(c,minlength=11) for c in it.combinations_with_replacement(range(11),8)],dtype=np.int8)
assert len(D)==math.comb(18,8)
v=8-D
sm=[((v>=e)@(1<<np.arange(11,dtype=np.int32))).astype(np.uint16) for e in range(5,9)]
local=np.array([[(s>>j)&1 for j in range(11)] for s in range(2048)],dtype=np.int32)
work=[]
unif_profiles=0
support_count=math.comb(24,11)
for n,size in levels[11]:
    cells=np.array([j for j in range(24) if n>>j&1])
    lb=b[local @ (1<<cells)]
    missing=(lb[sm[0]]>5)
    for e in range(6,9): missing &= lb[sm[e-5]]>e
    ids=np.flatnonzero(missing).astype(np.int32)
    unif_profiles+=(len(D)-len(ids))*size
    if len(ids): work.append((len(ids),n,size,cells,ids))
print("all-q 11-cell profiles:",len(D)*support_count,
      "uniform certificates:",unif_profiles,
      "nonuniform support orbits:",len(work),"of",len(levels[11]),
      "seconds",round(time.monotonic()-start,1),flush=True)

# Construct a covering by explicit selections. A single X,Y often
# covers hundreds of profiles beyond the one used to obtain it.
work.sort(key=lambda t:(t[0],t[1]))
remaining_orbits=len(work)
closed=support_count-sum(t[2] for t in work)
cert_profiles=unif_profiles
stats=Counter()
nofit=[]
emap=(2*np.arange(9)+1)//3
base=8-np.arange(9)+emap
xlimit=np.array([max((d for d in range(9) if x<=base[d]),default=-1) for x in range(10)])
for l,n,size,cells,ids in work:
    if time.monotonic()-start>256: break
    active=D[ids]
    missed=0
    M=np.zeros((4,6),dtype=np.int16)
    while len(active) and time.monotonic()-start<256:
        d=active[0].astype(int)
        B=8-d; H=B+emap[d]; K=2*B
        M.flat[cells]=B
        rc=query(M)
        if rc is not None:
            X=flow(M,rc).ravel()[cells]; Y=2*X
            stats['direct']+=1
        else:
            w=affine(cells,H,K)
            if w is None:
                if len(nofit)<4: nofit.append((hex(n),d.tolist()))
                active=active[1:]; missed+=1
                stats['no verified profile lift']+=1
                continue
            X,Y=w
            stats['affine']+=1
        assert verified(cells,X,Y,H,K)
        limit=np.minimum(xlimit[X],8-(Y+1)//2)
        covered=(active<=limit).all(axis=1)
        assert covered[0]
        cert_profiles+=int(covered.sum())*size
        active=active[~covered]
    if len(active): break
    remaining_orbits-=1
    if missed==0: closed+=size
    if remaining_orbits%2000==0:
        print("orbits left",remaining_orbits,"labelled supports closed",closed,"certs",dict(stats),flush=True)
print("all-q 11-cell supports fully certified:",closed,"of",support_count,
      "profiles certified:",cert_profiles,"of",len(D)*support_count,
      "unprocessed orbits:",remaining_orbits,"certificates:",dict(stats),
      "first profiles without a lift (NOT counterexamples):",nofit,flush=True)
```
