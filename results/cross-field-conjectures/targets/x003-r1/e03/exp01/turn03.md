```python
import io, json, os, tempfile, zipfile, hashlib
from pathlib import Path

CHECKER = r'''
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction as F
import numpy as np

D=2048
LABEL=list(product((-1,0,1),repeat=3))
LABEL=[p for p in LABEL if p>(0,0,0)]
LABEL+= [tuple(-x for x in p) for p in LABEL]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))

def registry():
    rules=set()
    for i in range(13):
        for m in combinations([j for j in range(26) if dot(LABEL[i],LABEL[j])==1],3):
            if dot(LABEL[m[0]],cross(LABEL[m[1]],LABEL[m[2]])):
                rules.update([((i,),m),(m,(i,))])
    for i,j in combinations(range(26),2):
        if (i,j)>tuple(sorted(((i+13)%26,(j+13)%26))): continue
        ms=[k for k in range(26) if dot(LABEL[i],LABEL[k])==dot(LABEL[j],LABEL[k])==1]
        rules.update(((i,j),m) for m in combinations(ms,2))
    return sorted(rules)
CAT=registry()
ENDS=((0,72,144,216,288),tuple(range(-288,289,72)),(0,72,144,216,288),
      (495,504,540,576,612,648),(432,468,504,540,560))
def roots(N=16):
    assert [(F(e[0],576),F(e[-1],576)) for e in ENDS]==[
        (0,F(1,2)),(-F(1,2),F(1,2)),(0,F(1,2)),(F(55,64),F(9,8)),(F(3,4),F(35,36))]
    assert all(all(a<b for a,b in zip(e,e[1:])) for e in ENDS)
    boxes=list(product(*(tuple(zip(e,e[1:])) for e in ENDS)))
    assert N>0 and N%2==0
    cubes=[]
    for ijk in product(range(-(N//2),N//2),repeat=3):
        # Exact minimum absolute coordinates on the CLOSED cube, in units of 1/N.
        t=tuple(max(0,i,-1-i) for i in ijk)
        if all((N+x)**2<=2*N*N for x in t) and sum(t)<=N: cubes.append(ijk)
    return boxes,cubes

SIG=np.array([(1,i,j) for i,j in product((-1,1),repeat=2)]+[(1,0,0),(0,1,0),(0,0,1)],dtype=np.int64)
def orient(N,cubes):
    # Independent of the coefficient formulas in turn 2: sample the homogeneous
    # rotation on a tensor grid and interpolate its polynomial numerators.
    assert 0<N<=2**15
    results=[]
    for start in range(0,len(cubes),64):
        ijk=np.asarray(cubes[start:start+64],dtype=np.int64)
        p=2*ijk[:,None,:]+np.array(list(product(range(3),repeat=3)))[None,:,:]
        w=2*N
        assert np.max(abs(p))<=w
        x,y,z=p.transpose(2,0,1)
        v2=(p*p).sum(-1)
        H=w*w+v2
        M=2*p[:,:,:,None]*p[:,:,None,:]+(w*w-v2)[:,:,None,None]*np.eye(3,dtype=np.int64)
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            M[:,:,j,k]-=2*w*p[:,:,i]
            M[:,:,k,j]+=2*w*p[:,:,i]
        Z=np.concatenate([H[:,:,None],(SIG@M).reshape(len(ijk),27,21)],axis=-1).reshape(-1,3,3,3,22)
        for axis in (1,2,3):
            A=Z.swapaxes(0,axis)
            e=A[0]+A[2]
            assert not (e%2).any()
            A[1]=2*A[1]-e//2
        Z=Z.reshape(len(ijk),27,22)
        h=Z[:,:,:1]; assert (h>0).all()
        f=D*Z[:,:,1:]
        results.append(np.stack([(f//h).min(1),-((-f)//h).min(1)],axis=1).reshape(-1,2,7,3))
    return np.concatenate(results)

def shape(W,box,labels):
    # Each coordinate is multi-affine on the shape rectangle: for the dual
    # coordinates use (1/r,1/s) in place of (r,s). Evaluate all 32 corners.
    assert 0<W<=2**20 and max(abs(t) for v in labels for t in v)<=8
    assert max(abs(t) for e in box for t in e)<=2*W and min(box[3]+box[4])>0
    a,b,c,r,s=np.array(list(product(*box)),dtype=np.int64).T[:,:,None]
    n,m,k=np.array(labels,dtype=np.int64).T[ :,None,:]
    u=W*m-a*n
    pairs=[((W*n+a*m+b*k,W),(r*(W*m+c*k),W*W),(s*k,W)),
           ((n,1),(u,r),(W*W*k-W*b*n-c*u,W*s))]
    sides=[]
    for row in pairs:
        lows=[]; highs=[]
        for v,h in row:
            lows.append((D*v//h).min(0))
            highs.append(-((-D*v)//h).min(0))
        sides.append((np.stack(lows,axis=-1),np.stack(highs,axis=-1)))
    return sides

def proj(A,B,l,h):
    # Components broadcast, last dimension is 3. No center/radius estimate.
    return (np.minimum(np.minimum(A*l,A*h),np.minimum(B*l,B*h)).sum(-1),
            np.maximum(np.maximum(A*l,A*h),np.maximum(B*l,B*h)).sum(-1))
def lengths(U,v,idx=None):
    a,b=U[:,0,:4],U[:,1,:4]
    l,h=v
    if idx is None:
        p,q=proj(a[:,:,None,:],b[:,:,None,:],l[None,None,:,:],h[None,None,:,:])
    else:
        p,q=proj(a,b,l[idx,None,:],h[idx,None,:])
    return np.maximum(-p,q).max(1)
def feasible_cut(W,box,v):
    a,b,c,r,s=box
    projbad=s[1]**2*W**2<r[0]**2*(W**2-c[1]**2)
    l,h=v
    bad=(np.maximum(-l,h)**2).sum(-1)<D**2
    return projbad,bad

@lru_cache(None)
def hull_data(ci):
    S=tuple(tuple(LABEL[i] for i in group) for group in CAT[ci])
    P,M=S
    assert all(any(v) for group in S for v in group)
    assert all(dot(p,m)==1 for p in P for m in M)
    gram=[]
    if tuple(map(len,S))==(2,2):
        for side,(u,v) in enumerate(S):
            assert u!=v
            gram.extend([(side,u,sub(u,v)),(side,v,sub(v,u))])
    else:
        side=0 if len(P)==1 else 1
        assert len(S[side])==1 and len(S[1-side])==3
        v,=S[side]
        A=S[1-side]
        d=dot(A[0],cross(A[1],A[2]))
        assert d
        for i in range(3):
            co=cross(A[(i+1)%3],A[(i+2)%3])
            gram.append((side,v,tuple(x*(1 if d>0 else -1) for x in co)))
    vs=sorted(set(P+M+tuple(v for _,p,q in gram for v in (p,q))))
    return ([tuple(vs.index(p) for p in group) for group in S],
            [(i,vs.index(p),vs.index(q)) for i,p,q in gram],vs)

def hull(W,box,U,ci):
    groups,tests,vs=hull_data(ci)
    bounds=shape(W,box,vs)
    for side,i,j in tests:
        l,h=bounds[side]
        if proj(l[i],h[i],l[j],h[j])[0]<0:
            return np.zeros(len(U),dtype=bool)
    ok=np.ones(len(U),dtype=bool)
    for ix,(l,h) in zip(groups,bounds):
        if len(ix)==1: continue
        p,q=proj(U[:,0,4:,None,:],U[:,1,4:,None,:],
                 l[None,None,list(ix),:],h[None,None,list(ix),:])
        ok &= ((p.min(2)>=0)|(q.max(2)<=0)).all(1)
    return ok

def rational_minima(N,ijk,W,box):
    A=tuple((F(i, N)+F(1,2*N)) for i in ijk)
    w=F(1); x,y,z=A
    d=1+x*x+y*y+z*z
    R=((1+x*x-y*y-z*z,2*(x*y-z),2*(x*z+y)),
       (2*(x*y+z),1-x*x+y*y-z*z,2*(y*z-x)),
       (2*(x*z-y),2*(y*z+x),1-x*x-y*y+z*z))
    a,b,c,r,s=[F(i+j,2*W) for i,j in box]
    T=((1,a,b),(0,r,r*c),(0,0,s))
    cols=[tuple(dot(row,col)/d for row in R) for col in zip(*T)]
    import math
    scale=math.lcm(*(t.denominator for col in cols for t in col))
    B=[tuple(int(t*scale) for t in col) for col in cols]
    C=[cross(B[(i+1)%3],B[(i+2)%3]) for i in range(3)]
    det=dot(B[0],C[0]); assert det>0
    def shortest(A,E):
        u=min(sum(map(abs,col)) for col in A)
        bds=[u*max(map(abs,col))//det for col in E]
        lengths=[(sum(abs(dot(n,row)) for row in zip(*A)),n)
                 for n in product(*(range(-b,b+1) for b in bds)) if n>(0,0,0)]
        return min(lengths),bds
    (p,n),bp=shortest(B,C); (q,m),bq=shortest(C,B)
    return F(p*q,det), (B,det,p,q,n,m,bp,bq)

def audit(old=None):
    boxes,cubes=roots()
    U=orient(16,cubes)
    T=np.zeros((len(boxes),len(cubes)),dtype=np.uint16) if old is None else old.copy()
    assert T.shape==(len(boxes),len(cubes))
    checked=[0]*3
    for i,box in enumerate(boxes):
        ids=T[i]
        v=shape(576,box,LABEL[:13])
        projbad,bad=feasible_cut(576,box,v[0])
        if old is not None:
            kz=ids>=65000
            assert np.all((ids<65014)|(ids<65000))
            if (ids==65000).any(): assert projbad
            if (ids>65000).any(): assert bad[ids[ids>65000]-65001].all()
            checked[0]+=int(kz.sum())
            t=np.flatnonzero((ids>0)&(ids<170))
            if len(t):
                p,q=np.divmod(ids[t]-1,13)
                assert (lengths(U[t],v[0],p)*lengths(U[t],v[1],q)<=3*D**4).all()
                checked[1]+=len(t)
            for leaf in np.unique(ids[(ids>=170)&(ids<65000)]):
                t=np.flatnonzero(ids==leaf)
                assert hull(576,box,U[t],int(leaf)-170).all(), (i,int(leaf))
                checked[2]+=len(t)
        if not (ids==0).any(): continue
        if projbad or bad.any():
            ids[ids==0]=65000 if projbad else 65001+int(np.flatnonzero(bad)[0])
            continue
        t=np.flatnonzero(ids==0)
        lens=[lengths(U[t],side) for side in v]
        p,q=[a.argmin(1) for a in lens]
        z=np.arange(len(t)); take=lens[0][z,p]*lens[1][z,q]<=3*D**4
        ids[t[take]]=1+13*p[take]+q[take]
    print("Independently replayed KZ, direct, hull leaves:",checked)
    print("After tighter corner/interval bounds, KZ direct hull gap:",
          [int(a.sum()) for a in (T>=65000,(T>0)&(T<170),(T>=170)&(T<65000),T==0)])
    return boxes,cubes,T
'''
ns={"__name__":"checker"}
exec(CHECKER,ns)
import numpy as np
old=None
files=sorted(Path(".").glob("kz-replay-*/coarse.zip"))
if files:
    with zipfile.ZipFile(files[0]) as z:
        raw=z.read("tree.u16le")
        assert hashlib.sha256(raw).hexdigest()=="9db6505bcfb6d00c5edcda3b0620c612498fa57d4cec30593b27df219ebe6d6f"
        roots=json.loads(z.read("roots.json"))
        boxes,cubes=ns["roots"]()
        assert all(roots[k]==json.loads(json.dumps(v)) for k,v in [("N",16),("W",576),("shapes",boxes),("chart",cubes)])
        old=np.frombuffer(raw,"<u2").reshape(len(boxes),len(cubes))
else:
    print("Prior archive not present in this run; constructing a fresh coarse tree, not claiming prior-leaf replay.")
boxes,cubes,T=ns["audit"](old)
ix=np.flatnonzero(T==0)
if len(ix):
    sampled=[]
    for k in np.unique(np.linspace(0,len(ix)-1,97,dtype=np.int64)):
        i,j=map(int,np.unravel_index(ix[k],T.shape))
        value,cert=ns["rational_minima"](16,cubes[j],576,boxes[i])
        sampled.append((value,i,j,cert))
    value,i,j,cert=max(sampled)
    print("Exact rational gap-center search:",len(sampled),"lattices; largest product",value,
          "at",i,j,"shape",boxes[i],"chart",cubes[j],"; B columns, det, P,Q, minimizers, coordinatewise label bounds:",cert)
dest=Path(tempfile.mkdtemp(prefix="kz-audit-",dir="."))
with zipfile.ZipFile(dest/"checked.zip","x",compression=zipfile.ZIP_DEFLATED) as z:
    z.writestr("checker.py",CHECKER)
    z.writestr("tree.u16le",T.astype("<u2").tobytes())
print("Exact checkpoint:",dest/"checked.zip","leaf SHA256",hashlib.sha256(T.astype("<u2").tobytes()).hexdigest())
```
