```python
from itertools import product
from collections import defaultdict, Counter
from math import comb
import numpy as np
import sympy as sp

# Screen S_7 invariance with all nine remaining coordinates unrestricted.
# On each 7-face store its even and odd values by occupancy. The alternating
# mass t is constant across the outside cube (degree cap 7). The alternating
# first moment v for any one inside bit is affine on the outside cube, since
# it is the Walsh numerator for the other six inside bits. Antipodality makes
# v odd, so it has no constant term in sign coordinates.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
D=(1,3,5,7)
T=sp.Matrix([[sum((-1)**i*C(d,i)*C(16-d,j-i) for i in range(j+1))
              for d in D] for j in range(9)])
L=T*sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()*sp.diag(sp.Rational(1,32),1,1,1)
den=int(sp.ilcm(*(sp.denom(x) for x in L)))
rows=np.array(den*L,dtype=np.int64)
profiles=[]
sizes=np.array([C(16,j) for j in range(9)],dtype=np.int64)
for k,z,a,b in product((85,86),range(2),range(17),range(121)):
    num=den*sizes+rows@np.array([k,2*z-1,2*a-16,2*b-120])
    if np.all((num%(2*den)==0)&(num>=0)&(num<=2*den*sizes)):
        profiles.append((k,num//(2*den)))
PN=np.array([v[:8] for k,v in profiles])
PK=np.array([k for k,v in profiles])
target=next(i for i,(k,N) in enumerate(profiles) if (k,*N[:3])==(85,0,14,105))

weights=np.array([C(7,j) for j in range(8)])
sg=(-1)**np.arange(8)
vw=sg*np.array([C(6,j)-C(6,j-1) for j in range(8)])
patterns=defaultdict(lambda:defaultdict(list))
for f in product((-1,1),repeat=8):
    f=np.array(f)
    patterns[int(f@(weights*sg))][int(f@vw)].append(f)

Y=np.array([s for s in product((0,1),repeat=9) if sum(s)<=4],dtype=np.int64)
js=Y.sum(axis=1)
assert len(Y)==256
# For v linear, write its nine absolute flip sizes as nonnegative deltas.
# Their sum is twice its maximum m. Every subset sum sub must have m-sub
# in the allowed range; this gives an exact small enumeration of slopes.
def slopes(vset):
    for m in sorted(v for v in vset if v>=0):
        choices=sorted(m-v for v in vset if -m<=v<m)
        def rec(ds,subs,left):
            if left==0:
                yield ds
                return
            if len(ds)==9: return
            for d in choices:
                if d>left: break
                if (ds and d<ds[-1]) or (9-len(ds))*left<d: continue
                new={u+d for u in subs}
                if all(m-u in vset for u in new):
                    yield from rec(ds+(d,),subs|new,left-d)
        yield from rec((),{0},2*m)

def orientations(ds):
    runs=sorted(Counter(ds).items())
    for neg in product(*(range(n+1) for d,n in runs)):
        yield np.array([a for (d,n),b in zip(runs,neg) for a in [-d]*b+[d]*(n-b)]
                       +[0]*(9-len(ds)),dtype=np.int64)

def layervec(j,f):
    # Combine the fiber over y and its antipode. Only layers 0..7 are
    # needed: layer 8 always has exactly half of its points positive.
    r=np.zeros(8,dtype=np.int64)
    for h in range(8):
        s=h+j
        if s<8 and f[h]==1: r[s]+=weights[h]
        if s>8 and f[h]==-1: r[16-s]+=weights[h]
    return r

stats=Counter()
surv=Counter()
best=-10**9
examples=[]
for t,groups in sorted(patterns.items()):
    vals=sorted(groups)
    idx={v:i for i,v in enumerate(vals)}
    nv=len(vals)
    # Store separate necessary extrema for the objective and each layer.
    mx=np.zeros((5*nv,17),dtype=np.int64)
    # Directions coupling different layers: after marginal screening,
    # separate each proposed target from the relaxed fiber polytope.
    vectors=[]
    for j in range(5):
        for v in vals:
            fs=groups[v]
            A=np.array([layervec(j,f) for f in fs])
            scores=[2*int((weights*(16-2*(j+np.arange(8))))@f) for f in fs]
            mx[j*nv+idx[v]]=np.r_[max(scores),A.max(axis=0),-A.min(axis=0)]
            vectors.append(A)
    for ds in slopes(set(vals)):
        stats["unsigned slope multisets"]+=1
        for a in orientations(ds):
            stats["signed layouts"]+=1
            assert a.sum()%2==0
            vs=a.sum()//2-Y@a
            codes=js*nv+np.searchsorted(vals,vs)
            cnt=np.bincount(codes,minlength=5*nv)
            u=cnt@mx
            best=max(best,int(u[0]))
            eligible=np.flatnonzero((2048*PK<=u[0])&np.all(PN<=u[1:9],axis=1)&
                                    np.all(-PN<=u[9:],axis=1))
            if not len(eligible): continue
            stats["layouts passing marginal screen"]+=1
            # Integer Frank-Wolfe separation, used only when it produces a
            # strict verified integer certificate. Scale each layer by its
            # binomial mass so the rare low layers are not ignored.
            live=np.flatnonzero(cnt)
            invscale=1/np.maximum(sizes[:8],1)**2
            for i in eligible:
                pt=PN[i]
                x=sum(cnt[h]*vectors[h][0] for h in live).astype(float)
                dead=False
                for it in range(100):
                    d=(pt-x)*invscale
                    if np.max(abs(d))<1e-14: break
                    di=np.rint(d/np.max(abs(d))*10**8).astype(np.int64)
                    s=sum(cnt[h]*vectors[h][int(np.argmax(vectors[h]@di))] for h in live)
                    if int((pt-s)@di)>0:
                        dead=True
                        break
                    e=s-x
                    norm=(e*invscale)@e
                    if norm<1e-14: break
                    x+=np.clip((d@e)/norm,0,1)*e
                if not dead:
                    surv[int(i)]+=1
                    if i==target and len(examples)<8: examples.append((t,a.tolist()))
print("exact parity-fiber screen S7 x trivial(9):",dict(stats))
print("unconstrained maximum numerator / 65536:",best,"/",65536)
print("remaining profile count",len(surv),"total candidate/profile pairs",sum(surv.values()))
print("target signed layouts",surv.get(target,0),"examples",examples)
print("survivors (k,N1,N2,layouts)",[(profiles[i][0],int(PN[i,1]),int(PN[i,2]),surv[i])
                                    for i in sorted(surv)])
```
