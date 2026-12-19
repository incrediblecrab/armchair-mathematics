```python
import itertools as it, json, pathlib, tempfile, time
from collections import Counter
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8span_",dir=".")).resolve()
V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
I=[p for p in V if 0<p[0]<p[1]<8]
ii=[ix[p] for p in I]
D=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            r=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): r[ix[p]]=k
            D.append(r)
D=np.array(D,dtype=np.int64); A=D[:,ii].copy()
sides=[[ix[0,i] for i in range(9)],[ix[i,8] for i in range(9)],[ix[i,i] for i in range(9)]]
P=np.concatenate([np.diff(np.eye(45,dtype=np.int64)[side],axis=0) for side in sides])
W=np.concatenate([P[k:k+7]-P[k+1:k+8] for k in (0,8,16)])
assert A.shape==(84,21)
def cost(m):
    return sum(1 for i in range(7) for j in range(i,7) if not m&(((1<<(j-i+1))-1)<<i))
def rat(v):
    f=[F(float(k)).limit_denominator(100000) for k in v]
    d=lcm(*(q.denominator for q in f))
    return np.array([int(q*d) for q in f],dtype=object)
def tup(a): return tuple(map(int,a))
def mask(a): return sum(1<<int(i) for i in np.flatnonzero(a))

# Resolve every distinct three-hive model printed in the last run,
# including all three anchors, even when the generating query had
# dropped enough gap assumptions to leave the target region.
raw=[
([-44,-33,-31,-22,-20,-24,-11,-9,-13,-17,-12,-2,-3,-7,-15,-13,-3,1,0,-5,-13,-14,-4,0,4,0,-8,-18,-15,-5,-1,3,0,-4,-13,-23,-16,-6,-2,2,-1,-4,-13,-22,-32],
 [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,-1,-1],
 [0,0,0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0]),
([-26,-21,-18,-16,-13,-13,-11,-8,-8,-8,-6,-3,-3,-3,-6,-9,-3,0,0,-1,-4,-12,-6,0,1,0,-3,-7,-15,-9,-3,1,1,-2,-6,-10,-21,-15,-9,-3,-3,-3,-7,-11,-15],
 [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,-1,0,0],
 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0]),
([-5,-1,1,0,4,4,1,5,5,4,-1,4,4,4,0,-7,0,0,0,0,-4,-13,-6,-6,-6,-6,-6,-11,-21,-13,-13,-13,-13,-13,-13,-18,-32,-24,-24,-24,-24,-24,-24,-24,-29],
 [0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],
 [1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
([-13,-5,12,-1,20,12,0,24,20,12,1,25,23,15,6,2,26,24,18,9,0,1,26,24,18,9,0,-9,-26,0,24,18,9,0,-9,-18,-56,-30,-6,18,9,0,-9,-18,-27],
 [-1,-1,-1,-1,-1,0,-1,-1,0,0,-1,-1,0,0,0,-1,-1,0,0,0,0],
 [0,-1,0,-1,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0])]
def tangent(S):
    Z=np.flatnonzero(S==0); G=A[Z]; k=len(G)
    res=linprog(np.r_[np.zeros(21),-np.ones(k)],A_ub=np.c_[-G,np.eye(k)],b_ub=np.zeros(k),
                bounds=[(None,None)]*21+[(0,1)]*k,method="highs")
    assert res.success
    x=rat(res.x[:21]); y=rat(-res.ineqlin.marginals)
    g=G@x
    assert min(g)>=0 and min(y)>=0 and not any(y@G) and all((g==0)==(y>0))
    return dict(Z=Z.tolist(),x=x.tolist(),y=y.tolist(),span=21-Matrix(G[g==0]).rank(),
                lineality=21-Matrix(G).rank())
resolved=[]
for h,u,v in raw:
    h=np.array(h); U=np.array([u,v],dtype=np.int64).T
    l,m,n=(P@h).reshape(3,8)
    h=h-h[0]-np.array([j*l[-1]+i*m[-1] for i,j in V])
    B=(P@h).reshape(3,8)
    assert min(B.flat)>=0 and not np.any(np.diff(B,axis=1)>0)
    S=D@h; E=A@U
    ts=[tangent(s) for s in (S,S+E[:,0],S+E[:,1])]
    assert all(min(s)>=0 for s in (S,S+E[:,0],S+E[:,1]))
    minors=[(i,j,int(U[i,0]*U[j,1]-U[i,1]*U[j,0])) for i,j in it.combinations(range(21),2)]
    unimod=next((x for x in minors if abs(x[2])==1),None)
    assert unimod
    costs=[cost(mask(-np.diff(b))) for b in B]
    print("normalized boundary",B.tolist(),"wall costs",costs,
          "all (span,lineality)",[(q["span"],q["lineality"]) for q in ts],flush=True)
    rec=dict(B=B.tolist(),h=h.tolist(),U=U.tolist(),tangents=ts,unimodular_minor=unimod)
    if ts[0]["span"]==2:
        # The two displacement columns parameterize the whole affine hull.
        # A unit minor identifies its integer lattice with Z^2.
        vert=set()
        for i,j in it.combinations(range(84),2):
            a,b=map(int,E[i]); c,d=map(int,E[j]); k=a*d-b*c
            if not k: continue
            e,f=-int(S[i]),-int(S[j])
            x,y=F(e*d-b*f,k),F(a*f-e*c,k)
            if all(int(s)+int(t)*x+int(z)*y>=0 for s,(t,z) in zip(S,E)):
                vert.add((x,y))
        print("exact polygon vertices in displacement coordinates",sorted(vert),flush=True)
        rec["vertices"]=[[str(x),str(y)] for x,y in sorted(vert)]
        if vert=={(0,0),(1,0),(0,1)}:
            print("all stretches exactly (M+1)(M+2)/2",flush=True)
    resolved.append(rec)
(work/"three-hive-models.json").write_text(json.dumps(resolved,separators=(",",":")))

# A size-independent tangent-span test for the *entire* remaining mask
# region. For mask m, sum integral prototype hives whose positive boundary
# gaps are permitted by m. Write B' for this sum's boundary. At ANY
# Horn-strict B of mask m, NB-B' is feasible for large N: trace is
# preserved, every proper c=1 Horn inequality has strict slack at B, and
# the Weyl equalities at B are equalities at B'. Determinant twists
# remove any negative last parts. Adding a real hive of boundary NB-B'
# embeds the prototype fiber into NP(B). Consequently three certified
# independent two-sided prototype directions prove span >=3 at EVERY
# anchor of B. This is a dimension certificate, NOT four hives at B.
#
# Generate prototypes from lambda of width <=2 and pairs of arbitrary
# column subsets. Validity is checked by all 84 integer slacks, so no
# assertion of generation completeness is needed.
cols=np.array([[(b>>k)&1 for k in range(8)] for b in range(256)],dtype=np.int16)
cum=np.c_[np.zeros(256,dtype=np.int16),cols.cumsum(axis=1,dtype=np.int16)]
base=np.array([np.minimum(i,cum[:,j]) for i,j in V],dtype=np.int16).T
r1,r2=np.triu_indices(256)
base=base[r1]+base[r2]
D16=D.astype(np.int16); W16=W.astype(np.int16)
sd=base@D16.T; gd=base@W16.T
size=1<<21
tab=np.zeros((size,2),dtype=np.uint64)
powers=(1<<np.arange(21,dtype=np.int64))
def packed(flags):
    q=np.zeros((len(flags),16),dtype="u1")
    q[:,:11]=np.packbits(flags,axis=1,bitorder="little")
    return q.view("<u8")
num=0
for a in range(9):
    for b in range(a+1):
        l=np.array([min(a,j)+min(b,j) for i,j in V],dtype=np.int16)
        slack=sd+l@D16.T
        ids=np.flatnonzero(slack.min(axis=1)>=0)
        if not len(ids): continue
        gg=gd[ids]+l@W16.T
        assert np.all(gg>=0)
        masks=(gg>0).astype(np.int32)@powers
        ss=packed(slack[ids]>0)
        np.bitwise_or.at(tab[:,0],masks,ss[:,0]); np.bitwise_or.at(tab[:,1],masks,ss[:,1])
        num+=len(ids)
orig_ids=np.flatnonzero(np.any(tab!=0,axis=1)); orig=tab[orig_ids].copy()
def bitperm(arr,pm,outlen):
    out=np.zeros((len(arr),(outlen+63)//64),dtype=np.uint64)
    for k,j in enumerate(pm):
        out[:,j//64]|=((arr[:,k//64]>>(k%64))&1)<<(j%64)
    return out
didx={r.tobytes():k for k,r in enumerate(D)}
widx={r.tobytes():k for k,r in enumerate(W)}
for pp in it.permutations(range(3)):
    def tr(p):
        i,j=p; z=[i,j-i,8-j]; a,b,_=(z[k] for k in pp)
        return a,a+b
    perm=[ix[tr(p)] for p in V]
    dm=[didx[r.tobytes()] for r in D[:,perm]]
    wm=[widx[r.tobytes()] for r in W[:,perm]]
    src=bitperm(orig_ids.astype(np.uint64)[:,None],wm,21)[:,0]
    dest=bitperm(orig,dm,84)
    np.bitwise_or.at(tab[:,0],src,dest[:,0]); np.bitwise_or.at(tab[:,1],src,dest[:,1])
for k in range(21):
    t=tab.reshape(-1,2,1<<k,2)
    t[:,1]|=t[:,0]
cs=np.array([cost(k) for k in range(128)],dtype=np.int16)
ids=np.arange(size,dtype=np.int32)
c0,c1,c2=cs[ids&127],cs[(ids>>7)&127],cs[ids>>14]
total=c0+c1+c2
domain=(np.maximum.reduce([c0,c1,c2])<=9)&(total<=13)
dids=ids[domain]; t=tab[dids]
piv=np.zeros(len(t),dtype=np.uint32); cnt=np.zeros(len(t),dtype=np.int8)
def covers(need):
    return ((t[:,0]&need[0])==need[0])&((t[:,1]&need[1])==need[1])
# Different leading pivots make the exhibited directions independent.
for k in range(21):
    for other in [()] + [(j,) for j in range(k+1,21)]:
        w=A[:,k].copy()
        if other: w+=A[:,other[0]]
        yes=covers(packed((w!=0)[None,:])[0])
        piv[yes]|=np.uint32(1<<k)
for k in range(21): cnt+=((piv>>k)&1).astype(np.int8)
ok=cnt>=3
print("integral prototypes before symmetry",num,"original nonempty gap buckets",len(orig_ids),
      "ordered target masks",len(dids),"with three elementary pivots",int(ok.sum()),flush=True)
# For remaining masks get exact integer kernel vectors; reuse each
# certificate on all compatible prototype sums, not just its source.
pending=np.flatnonzero(~ok)
qorder=pending[np.argsort(-total[dids[pending]],kind="stable")]
extra=[]; insufficient={}; processed=0
for z in qorder:
    if time.monotonic()-start>180: break
    if ok[z]: continue
    sig=tuple(map(int,t[z]))
    if sig in insufficient: continue
    zero=[i for i in range(84) if not sig[i//64]>>(i%64)&1]
    ns=Matrix(A[zero]).nullspace() if zero else list(map(Matrix,np.eye(21,dtype=int)))
    processed+=1
    if len(ns)<3:
        insufficient[sig]=len(ns)
        continue
    us=[]
    for q in ns[:3]:
        den=lcm(*(int(x.q) for x in q))
        us.append([int(x*den) for x in q])
    arr=np.array(us,dtype=np.int64)
    assert Matrix(arr).rank()==3 and not np.any(A[zero]@arr.T)
    need=packed(np.any(A@arr.T,axis=1)[None,:])[0]
    ok|=covers(need)
    extra.append([int(dids[z]),us])
print("exact prototype dimension >=3, ordered masks (cost, certified, total):",
      [(j,int(np.sum(ok&(total[dids]==j))),int(np.sum(total[dids]==j))) for j in range(14)],flush=True)
print("extra kernel certificates",len(extra),"distinct sub-3 prototype spans seen",
      sorted(Counter(insufficient.values()).items()),"exact kernel queries",processed,
      "unresolved masks",int((~ok).sum()),"seconds",round(time.monotonic()-start,1),flush=True)
np.savez_compressed(work/"span-audit.npz",prototype_masks=orig_ids,prototype_supports=orig,
                    target_masks=dids,span_certified=ok,elementary_pivots=piv)
(work/"extra-directions.json").write_text(json.dumps(extra,separators=(",",":")))
print("audit directory",work,flush=True)
```
