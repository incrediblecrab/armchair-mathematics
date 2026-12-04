```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import isqrt
import hashlib, struct, zlib, base64, time
import numpy as np

# Extend the turn-7 local tree to ALL orientations of a shape neighborhood.
# B = R (A+E), |E_ij| <= 1/H. Reflections do not affect either systole.
# The same nearest-quaternion chart covers R as in turn 1, now relative to A.
A=np.array([[4,2,4],[4,-3,-6],[4,7,-2]],dtype=np.int64)
H=256
S=65536
L=[v for v in product((-1,0,1),repeat=3) if v>(0,0,0)]
L += [tuple(-x for x in v) for v in L]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def ceilroot(n):
    v=isqrt(n)
    return v+int(v*v<n)
def ceildiv(n,d): return -((-n)//d)

cat=set()
for p in range(13):
    ms=[i for i in range(26) if dot(L[p],L[i])==1]
    for m in combinations(ms,3):
        if dot(L[m[0]],cross(L[m[1]],L[m[2]])):
            cat.update([((p,),m),(m,(p,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)): continue
    ms=[i for i in range(26) if all(dot(L[i],L[j])==1 for j in p)]
    cat.update((p,m) for m in combinations(ms,2))
cat=sorted(cat)
assert len(cat)==976

def co(A):
    return np.stack([np.cross(A[...,i-2],A[...,i-1]) for i in range(3)],axis=-1)
C=co(A)
Av=H*A+np.array(list(product((-1,1),repeat=9)),dtype=np.int64).reshape(-1,3,3)
Cv=co(Av)
detmin=int((Av[:,:,0]*Cv[:,:,0]).sum(1).min())
assert detmin>0
# A column image, a cofactor image, and the determinant are each separately
# affine in every matrix entry, hence their ranges lie in the corner hulls.
@lru_cache(None)
def shape(side,label):
    arr=(Av,Cv)[side]@label
    return tuple(map(int,arr.min(0))),tuple(map(int,arr.max(0)))
def gram(side,u,v):
    a,b=shape(side,u); c,d=shape(side,v)
    return sum(min(x*z,x*w,y*z,y*w) for x,y,z,w in zip(a,b,c,d))>=0
def valid(P,M):
    assert all(dot(L[p],L[m])==1 for p in P for m in M)
    if len(P)==len(M)==2:
        for i,t in enumerate((P,M)):
            u,v=(L[k] for k in t)
            if not (gram(i,u,sub(u,v)) and gram(i,v,sub(v,u))): return False
        return True
    side=int(len(M)==1)
    n=L[(P,M)[side][0]]
    V=[L[j] for j in (M,P)[side]]
    d=dot(V[0],cross(V[1],V[2]))
    assert d
    for i in range(3):
        w=cross(V[i-2],V[i-1])
        if not gram(side,n,tuple(t if d>0 else -t for t in w)): return False
    return True
active=[i for i,c in enumerate(cat) if valid(*c)]
# Encoded labels 0..25 primal, 26..51 dual; 52 = unconstrained.
def group(side,t):
    v=[26*side+j for j in t] if len(t)>1 else []
    return v+[52]*(3-len(v))
rr=np.array([group(0,cat[i][0])+group(1,cat[i][1]) for i in active]).T
ww=np.concatenate([(M@np.array(L[:13]).T).T for M in (A,C)])
n2=(ww*ww).sum(1)
shape_axis=[];shape_len=[]
for j,w in enumerate(ww):
    side,t=divmod(j,13)
    den=H**(side+1)
    lo,hi=shape(side,L[t])
    dif=[max(abs(den*int(q)-l),abs(den*int(q)-h)) for q,l,h in zip(w,lo,hi)]
    e=sum(z*z for z in dif)*S*S
    shape_axis.append(ceildiv(ceilroot(e),den))
    shape_len.append(ceildiv(ceilroot(3*e),den))
shape_axis=np.array(shape_axis)
shape_len=np.array(shape_len)
# Physical angular speed of R(1,v) along dv is at most 2*||dv||_2:
# normalize (1,v) on S^3 (speed <=||dv||), then use the double cover.
# On a cube of width 1/N, ||(R-Rcenter)w||_2 <= sqrt(3)*||w||_2/N.
speed=np.array([ceilroot(3*int(z)*S*S) for z in n2])
speed1=np.array([ceilroot(9*int(z)*S*S) for z in n2])
BITS=np.array([170,204,240],dtype=np.uint8)
ORIENT=np.array(list(product((0,1),repeat=3)),dtype=np.int32)
def masks(lo,hi):
    # Return masks of proved and of still possible closed orthants.
    def calc(pos,neg):
        m=np.where(pos,BITS,0).astype(np.uint8)|np.where(neg,~BITS,0).astype(np.uint8)
        m=np.bitwise_and.reduce(m,axis=-1)
        n=m.copy()
        for shift,k in ((1,85),(2,51),(4,15)):
            n=((n&k)<<shift)|((n>>shift)&k)
        return np.concatenate([m[:,:13],n[:,:13],m[:,13:],n[:,13:],
                               np.full((len(m),1),255,dtype=np.uint8)],1)
    return calc(lo>=0,hi<=0),calc(hi>=0,lo<=0)
def matches(m,r=rr):
    return ((m[...,r[0]]&m[...,r[1]]&m[...,r[2]])!=0)&((m[...,r[3]]&m[...,r[4]]&m[...,r[5]])!=0)

signed=[]
signmap={}
def signedleaf(atom,minus,plus):
    key=(atom,minus,plus)
    if key not in signmap:
        assert len(signed)<30000
        signmap[key]=2000+len(signed);signed.append(key)
    return signmap[key]

def splitone(lo,hi,mask,possible):
    sel=np.flatnonzero(matches(possible))
    if not len(sel): return 0
    rules=rr[:,sel]
    # No orientation-orthant check for a singleton. For the other labels,
    # try a split only if it can complete a rule: all still unproved
    # individual-coordinate signs in that rule must refer to the same atom.
    atoms=set()
    for col in rules.T:
        keys=set()
        for v in set(map(int,col))-{52}:
            side,j=divmod(v,26);t=13*side+j%13
            keys.update(3*t+k for k in range(3) if lo[t,k]<0<hi[t,k])
        if len(keys)==1: atoms.update(keys)
    for atom in sorted(atoms):
        t,k=divmod(atom,3)
        side,j=divmod(t,13);idx=26*side+j
        branches=[]
        for positive in (False,True):
            b=mask.copy()
            m=mn=255
            for d,bit in enumerate(map(int,BITS)):
                pos=(lo[t,d]>=0) if d!=k else positive
                neg=(hi[t,d]<=0) if d!=k else not positive
                m &= (bit if pos else 0)|(255^bit if neg else 0)
                mn &= (bit if neg else 0)|(255^bit if pos else 0)
            b[idx],b[idx+13]=m,mn
            success=np.flatnonzero(matches(b,rules))
            if not len(success):break
            branches.append(active[sel[success[0]]])
        if len(branches)==2: return signedleaf(atom,*branches)
    return 0

def check(N,ijk):
    assert N<=8192
    m=np.maximum(0,np.maximum(ijk,-ijk-1)).astype(np.int64)
    outside=((N+m.max(1))**2>2*N*N)|(m.sum(1)>N)
    out=np.zeros(len(ijk),dtype=np.uint16)
    out[outside]=65000
    rows=np.flatnonzero(~outside)
    if not len(rows):return out
    pp=(2*ijk[rows]+1).astype(np.int64)
    w=2*N
    h=w*w+(pp*pp).sum(1)
    R=2*pp[:,:,None]*pp[:,None,:]+(2*w*w-h)[:,None,None]*np.eye(3,dtype=np.int64)
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        R[:,j,k]-=2*w*pp[:,i]
        R[:,k,j]+=2*w*pp[:,i]
    f=(R@ww.T).transpose(0,2,1)
    # All products here fit int64, including the direct comparison which
    # first rounds the determinant DOWN instead of multiplying by H^3.
    d=h[:,None,None]
    rad=shape_axis+(speed+N-1)//N
    rad1=shape_len+(speed1+N-1)//N
    lo=S*f//d-rad[:,None]; hi=-((-S*f)//d)+rad[:,None]
    lens=-((-S*abs(f).sum(2))//h[:,None])+rad1
    i,j=lens[:,:13].argmin(1),lens[:,13:].argmin(1)
    z=np.arange(len(rows))
    ok=lens[z,i]*lens[z,13+j]<=3*detmin*S*S//(H**3)
    out[rows[ok]]=1+13*i[ok]+j[ok]
    live=np.flatnonzero(~ok)
    if not len(live): return out
    lo,hi=lo[live],hi[live]
    a,b=masks(lo,hi)
    yes=matches(a)
    k=yes.argmax(1); ok=yes[np.arange(len(k)),k]
    out[rows[live[ok]]]=170+np.array(active)[k[ok]]
    if N>=16:
        for ix in np.flatnonzero(~ok):
            out[rows[live[ix]]]=splitone(lo[ix],hi[ix],a[ix],b[ix])
    return out

# Breadth-first tree: start with eight width-1/2 cubes in lexicographic
# order. 65535 consumes all eight closed midpoint children at the next level.
# 0 explicitly records a gap; it is NEVER accepted as a proof leaf.
print("Shape neighborhood |E_ij| <= 1/",H,"positive det lower numerator / H^3:",detmin,
      "uniformly valid Gram rules",len(active),flush=True)
start=time.monotonic(); N=2; cubes=ORIENT-1;levels=[];counts=Counter()
while True:
    vals=np.concatenate([check(N,t) for t in np.array_split(cubes,(len(cubes)+255)//256)])
    gaps=cubes[vals==0]
    print("N",N,"checked",len(cubes),"direct",int(((vals>0)&(vals<170)).sum()),
          "hull",int(((vals>=170)&(vals<2000)).sum()),"sign-split",int(((vals>=2000)&(vals<65000)).sum()),
          "still open",len(gaps),flush=True)
    counts.update(map(int,vals[vals!=0]))
    stop=not len(gaps) or N>=1024 or len(gaps)>12000 or time.monotonic()-start>120
    if not stop: vals[vals==0]=65535
    levels.append(vals.astype("<u2").tobytes())
    if stop: break
    cubes=(2*gaps[:,None,:]+ORIENT[None,:,:]).reshape(-1,3)
    N*=2
tree=b"".join(levels)
entry=b"".join(struct.pack("<HHH",*v) for v in signed)
data=struct.pack("<II",len(signed),len(tree))+entry+tree
compressed=zlib.compress(data,9)
print("Tree bytes, compressed, SHA256:",len(data),len(compressed),hashlib.sha256(data).hexdigest(),
      "sign nodes used",sum(v for k,v in counts.items() if 2000<=k<65000))
if len(compressed)<=8500: print("TREE base85(zlib):",base64.b85encode(compressed).decode())
else: print("Deterministic tree specified by this generator; not embedding the oversized byte string.")
if len(gaps):
    # Search a retained box using rational rotations. A non-counterexample
    # from the tube center is not a claim about the rest of the tube.
    from fractions import Fraction as F
    i,j,k=map(int,gaps[len(gaps)//2])
    w=2*N;x,y,z=2*i+1,2*j+1,2*k+1
    f=np.array([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
                [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
                [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]],dtype=object)
    br=f@A.astype(object); cr=co(br.astype(np.int64)) if f.max()<10**6 else None
    cols=list(map(tuple,br.T.tolist()))
    cs=[cross(cols[j-2],cols[j-1]) for j in range(3)]
    d=dot(cols[0],cs[0])
    def sv(U,V):
        m=min(sum(map(abs,v)) for v in U)
        b=[m*max(map(abs,v))//d for v in V]
        return min(sum(abs(dot(row,t)) for row in zip(*U)) for t in product(*(range(-i,i+1) for i in b)) if any(t)),b
    p,bp=sv(cols,cs);q,bq=sv(cs,cols)
    print("Unresolved orientation lower corner",(i,j,k),"/",N,"tested E=0 midpoint:",
          "B columns",cols,"det,P,Q",d,p,q,"bounds",bp,bq,"product",F(p*q,d))
else:
    print("Full orientation fiber, including seams, certified at 3 for EVERY shape in the stated neighborhood.")
```
