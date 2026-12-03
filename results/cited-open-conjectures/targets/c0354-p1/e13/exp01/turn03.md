```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="partial-block-"))
source = r'''
from functools import cache
from fractions import Fraction as F
from math import comb
from collections import Counter
import gzip, json, time
import numpy as np
from scipy.optimize import linprog

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if not t: return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def B(d,p,q):
    if min(p,q)==0: return K(d+p+q,max(p,q))
    return (1 << (d%2))*max(L(p+2*r,r)*L(q+2*(d//2-r),d//2-r)
                              for r in range(d//2+1))

@cache
def structure(d):
    s=d//2
    z=np.arange(1<<d,dtype=np.int32)
    pre=[np.zeros(len(z),dtype=np.int8)]
    peak=pre[0].copy()
    for j in range(1,d+1):
        pre.append((pre[-1]+((z>>(j-1))&1)).astype(np.int8))
        np.maximum(peak,2*pre[-1]-j,out=peak)
    ab=[(a,b) for a in range(s+1) for b in range(s-a)]
    seeds=[None]+[(r,e) for r in range(s+1) for e in (0,1)]
    caps={seed:[] for seed in seeds}
    for a,b in ab:
        good=(peak>=2*a)&(peak>=2*pre[-1]+2*b-d)
        caps[None].append(int(good.sum()))
        for r,e in seeds[1:]:
            k=2*r+e
            caps[r,e].append(int(np.count_nonzero(good & (pre[k]>=a+r)
                & (pre[-1]-pre[k]<=s-r+1-e-b))))
    return ab,seeds,caps

def normalized(d,p,q):
    return U(d,min(p,q),max(p,q))

@cache
def branch_data(d,p,q):
    ab,seeds,caps=structure(d)
    ids=[k for k,(a,b) in enumerate(ab) if a<=p and b<=q]
    layers=[ab[k] for k in ids]
    weights=[C(p,a)*C(q,b) for a,b in layers]
    H=[normalized(d-2*a-2*b,2*a,2*b) for a,b in layers]
    out=[]
    for seed in seeds:
        if seed is not None and (seed[0]>p or d//2-seed[0]>q): continue
        fixed=0 if seed is None else C(p,seed[0])*C(q,d//2-seed[0])
        cap=[min(h,caps[seed][k]) for h,k in zip(H,ids)]
        out.append((seed,fixed,cap,fixed+sum(w*c for w,c in zip(weights,cap))))
    return layers,weights,out

@cache
def U(d,p,q):
    # Independently reproducible RHS; no product-optimality assumption.
    assert d>=1 and d%2==1 and 0<=p<=q
    n=d+p+q
    if p==0: return K(n,q)
    if p==1: return K(n-1,q)
    base=B(d,p,q)
    # Kleitman's diameter bound follows also from Filmus, Thm 5.1 (m=2,s=1).
    h=min(K(n,p+q), (K(n,p)*K(n,q)) >> n)
    if h>base:
        h=min(h,max([base]+[x[3] for x in branch_data(d,p,q)[2]]))
    if h>base and d>=3:
        # Partition by the first bit, or by the last bit. Either recursion
        # removes one coordinate, including on the zero-defect branch.
        h=min(h,normalized(d,p-1,q)+normalized(d-2,p+1,q))
        if h>base and p!=q:
            h=min(h,normalized(d,p,q-1)+normalized(d-2,p,q+1))
    assert h>=base
    return h

def raw_residual(limit):
    residual=[]
    for q in range(2,limit+1):
        for p in range(2,q+1):
            base=B(17,p,q)
            if any(row[3]>base for row in branch_data(17,p,q)[2]):
                residual.append((p,q))
    return residual

def system(p,q,use_floor=False):
    d,s=17,8
    layers,w,branches=branch_data(d,p,q)
    tags=[]; arrays=[]; heights=[]
    Aidx=np.array([a for a,b in layers]); Bidx=np.array([b for a,b in layers])
    for u in range(min(p,s)+1):
        for v in range(min(q,s-u)+1):
            if u+v>=s: continue  # no variable left; true for every feasible seed
            x,y=np.indices((p-u+1,q-v+1))
            x=x.ravel(); y=y.ravel()
            keep=(x!=p)|(y!=q)
            x=x[keep]; y=y[keep]
            if not len(x): continue
            left=np.array([[C(i,a-u) for a in Aidx.tolist()] for i in range(p-u+1)],dtype=np.int64)
            right=np.array([[C(i,b-v) for b in Bidx.tolist()] for i in range(q-v+1)],dtype=np.int64)
            mat=left[x]*right[y]
            take=np.any(mat,axis=1)
            if not np.any(take): continue
            xy=list(zip(x[take].tolist(),y[take].tolist()))
            arrays.append(mat[take])
            tags.extend((i,j,u,v) for i,j in xy)  # i,j here are REMAINING block sizes
            f=B if use_floor else normalized
            heights.extend(f(d-2*(u+v),i+2*u,j+2*v) for i,j in xy)
    return layers,w,branches,tags,np.vstack(arrays),np.asarray(heights,dtype=np.int64)

def solve(p,q,detail=False,use_floor=False):
    base=B(17,p,q)
    layers,w,branches,tags,A,h0=system(p,q,use_floor)
    bybranch=[]
    for seed,fixed,cap0,box0 in branches:
        cap=list(cap0)
        if use_floor:
            cap=[min(c,B(17-2*(a+b),2*a,2*b)) for c,(a,b) in zip(cap,layers)]
        box=fixed+sum(wi*ci for wi,ci in zip(w,cap))
        if box<=base:
            bybranch.append((seed,box,[]))
            continue
        h=h0 if seed is None else h0-np.fromiter(
            (C(x,seed[0]-u)*C(y,8-seed[0]-v) for x,y,u,v in tags),
            dtype=np.int64,count=len(tags))
        assert np.min(h)>=0
        # Rows with h=0 force every incident variable to zero.
        zeros=np.flatnonzero(h==0)
        if len(zeros):
            for l in np.flatnonzero(A[zeros].any(axis=0)): cap[l]=0
        scale=np.maximum(1,h)
        caparr=np.array(cap,dtype=float)
        cost=np.asarray(w,dtype=float)*caparr/base
        sub=[]
        val=F(fixed+sum(wi*ci for wi,ci in zip(w,cap)))
        cert=[]
        for it in range(60):
            if val<base+1: break
            if not sub:
                x=np.ones(len(w))
            else:
                arr=A[sub]*caparr/scale[sub,None]
                res=linprog(-cost,A_ub=arr,b_ub=h[sub]/scale[sub],
                            bounds=(0,1),method="highs-ds")
                assert res.success,res.message
                x=res.x
                # Recover in original integer units. Box multipliers are
                # deterministic coefficient deficits; verification is exact.
                cover=[F(0)]*len(w)
                val=F(fixed); cert=[]
                for idx,z in zip(sub,-res.ineqlin.marginals):
                    if z<=0: continue
                    mult=F(float(z)*base/int(scale[idx])).limit_denominator(10**8)
                    if not mult: continue
                    cert.append([tags[idx],str(mult)])
                    val+=mult*int(h[idx])
                    for l,ai in enumerate(A[idx].tolist()):
                        if ai: cover[l]+=mult*ai
                val+=sum(ci*max(F(0),wi-yi) for ci,wi,yi in zip(cap,w,cover))
                if val<base+1: break
            violation=(np.einsum("ij,j->i",A,x*caparr,optimize=False)-h)/scale
            if sub: violation[sub]=0
            k=min(14,len(h))
            new=[int(i) for i in np.argpartition(violation,-k)[-k:] if violation[i]>1e-9]
            if not new: break
            sub.extend(new)
        if detail:
            print("  seed",seed,"box",box,"verified upper",str(val),
                  "floor gap",int(val)-base,"active rows",len(cert),flush=True)
        bybranch.append((seed,int(val),cert))
    return [(s,h) for s,h,c in bybranch], {
        "p":p,"q":q,"B":base,"row_tag":"unfixed-left,unfixed-right,u,v",
        "branches":bybranch,"zero_rhs":"zero all incident columns before box correction"}

def survey(work):
    start=time.monotonic()
    resid=raw_residual(83)
    print("Independent seed/layer box residual inside 2<=p<=q<=83:",len(resid),
          "max q",max(q for p,q in resid),flush=True)
    print("H on 17 coordinates (a,b,H,excess over product):",
          [(a,b,normalized(17-2*(a+b),2*a,2*b),
            normalized(17-2*(a+b),2*a,2*b)-B(17-2*(a+b),2*a,2*b))
           for a,b in structure(17)[0] if 0<a<=b],flush=True)
    from pathlib import Path
    work=Path(work)
    (work/"box-residual.json").write_text(json.dumps(resid))
    cnt=Counter(); cleared=[]; live=[]
    # Apply the full cut family on the small-parameter end of the residual.
    # Do not silently substitute the missing 1,569-pair list.
    batch=[(p,q) for p,q in resid if q<=12]
    with gzip.open(work/"small-duals.jsonl.gz","wt") as f:
        for p,q in batch:
            ans,rec=solve(p,q,detail=(p,q)==(4,4))
            f.write(json.dumps(rec,separators=(",",":"))+"\n")
            base=B(17,p,q)
            old=sum(x[3]>base for x in branch_data(17,p,q)[2])
            new=sum(h>base for s,h in ans)
            cnt["old_live_branches"]+=old
            cnt["new_live_branches"]+=new
            (live if new else cleared).append((p,q))
            if time.monotonic()-start>225: break
    print("Independent full-row batch:",len(cleared)+len(live),"of",len(batch),
          "newly cleared pairs",cleared,"branch counts",dict(cnt),flush=True)
    print("Surviving pairs in batch",live,"seconds",round(time.monotonic()-start,1),
          "archive",str(work),flush=True)
'''
(work/"slices.py").write_text(source)
import sys
sys.path.insert(0,str(work))
import slices
slices.survey(work)
```
