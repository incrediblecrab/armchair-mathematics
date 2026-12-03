```python
from math import comb
from functools import cache
from pathlib import Path
from itertools import product
from fractions import Fraction
from collections import Counter
import gzip, json, tempfile, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-rank-diameter17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if t == 0:
        return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(n-e,r)

@cache
def uniform(n,k,t):
    if t <= max(0,2*k-n):
        return C(n,k)
    if t > k:
        return 0
    return max(sum(C(t+2*r,j)*C(n-t-2*r,k-j) for j in range(t+r,k+1))
               for r in range((n-t)//2+1))

small = {(2,14):2,(4,12):2,(6,10):2,(8,8):2,(2,12):30,(4,10):26,
         (6,8):22,(2,10):212,(4,8):158,(6,6):162,(2,8):940,(4,6):784}
def layercap(a,b):
    t,u = sorted((2*a,2*b))
    if not t:
        return K(17,u)
    return small.get((t,u),min(2*L(16,8-a-b),K(17,t)*K(17,u)//(1<<17)))

S = np.arange(1<<17,dtype=np.int32)
pc = np.fromiter((i.bit_count() for i in range(1<<17)),np.int16)
F = np.array([pc[S&((1<<j)-1)] for j in range(18)])
peak = (2*F-np.arange(18,dtype=np.int16)[:,None]).max(axis=0)
layers = [(a,b) for a in range(8) for b in range(8-a)]
types = [(a,b,k) for a,b in layers for k in range(2*a,18-2*b)]
a,b,k = np.array(types,np.int16).T
el = a+b
u = k-a+b                         # total rank minus p
N = len(types)
ids = {t:i for i,t in enumerate(types)}
lc = np.array([layers.index((A,B)) for A,B,j in types])
H = np.array([layercap(A,B) for A,B in layers],np.int64)
uni = np.array([uniform(17,j,max(2*A,2*j-17+2*B)) for A,B,j in types])
good = [S[peak>=np.maximum(2*A,2*pc+2*B-17)] for A,B in layers]

# Integer inequalities on counts of shifted middle traces in rank cells.
# At fixed full rank u and ell=a+b, there is at most one label at each
# trace rank k. Any two such traces have distance <=2(min(u,17-u)-ell).
# All ranks have the same parity. Dropping coordinate 17 is injective
# and preserves the diameter bound; Kleitman in dimension 16 applies.
# Also combine DIFFERENT ell: choose at each rank the least feasible
# ell >= l with parity k-u. The corresponding cells have disjoint ranks.
# All traces in their union have diameter <= 2 min(u,17-u)-2l,
# even without fixed parity. Test rank-parity versions separately.
rows = []
def row(terms,rhs,kind):
    if terms:
        rows.append((tuple(terms),int(rhs),kind))
for h,(A,B) in enumerate(layers):
    row([(int(i),1) for i in np.flatnonzero(lc==h)],H[h],"layer")
for U in range(18):
    for low in range(8):
        for par in (-1,0,1):
            js = []
            for j in range(18):
                if par>=0 and j%2!=par:
                    continue
                choices=np.flatnonzero((k==j)&(u==U)&(el>=low))
                if len(choices):
                    js.append(int(choices[np.argmin(el[choices])]))
            if len(js)<2:
                continue
            rad=min(U,17-U)-low
            if rad>=0:
                row([(i,1) for i in js],L(16 if par>=0 else 17,rad),"rank-diameter")
# Additional useful union constraint: for fixed ell and a rank band,
# each cell of a chosen affine diagonal k-2a belongs to a DIFFERENT
# trace rank from every other cell on that diagonal. Combine diagonals
# of opposite parity; their relative Hamming distance has the sharper
# joint upper bound min(u1+u2,34-u1-u2)-2ell.
for ell in range(8):
    for U in range(18):
        for V in range(U+1,18,2):
            ix=np.flatnonzero((el==ell)&((u==U)|(u==V)))
            if len(ix)<2:
                continue
            assert len(set(map(int,k[ix])))==len(ix)
            D=max(min(x+y,34-x-y)-2*ell for x,y in product((U,V),repeat=2))
            if D<0:
                continue
            cap=(2*L(16,D//2) if D%2 and D<17 else
                 (1<<17) if D>=17 else L(17,D//2))
            row([(int(i),1) for i in ix],cap,"two-ranks")
# Saturation and shifting: one can decrease either defect count without
# changing the trace. Moving a middle one to a head hole or moving a
# tail one into the middle forces its entire one-step shadow.
for i,(A,B,j) in enumerate(types):
    for AA,BB,jj in ((A-1,B,j),(A,B-1,j),(A-1,B,j-1),(A,B-1,j+1)):
        z=ids.get((AA,BB,jj))
        if z is not None:
            v,w=C(17,j),C(17,jj)
            row([(i,w),(z,-v)],0,"shadow")

# Stronger than normalized shadows: a k-uniform family inside a rank
# cell is t-intersecting. Katona's intersecting shadow theorem supplies
# its shadow ratio on 2k-t coordinates rather than on 17 coordinates.
for i,(A,B,j) in enumerate(types):
    for reverse in (False,True):
        n1=17-j if reverse else j
        defect=B if reverse else A
        need=max(2*(B if reverse else A),2*n1-17+2*(A if reverse else B))
        for t in range(1,min(defect,need)+1):
            tgt=(A,B-t,j+t) if reverse else (A-t,B,j-t)
            z=ids.get(tgt)
            if z is not None:
                dim=2*n1-need
                row([(i,C(dim,n1-t)),(z,-C(dim,n1))],0,"Katona-shadow")

def matrix(rows,N):
    rr=[]; cc=[]; dd=[]; rhs=[]
    for h,(terms,d,kind) in enumerate(rows):
        for j,c in terms:
            rr.append(h); cc.append(j); dd.append(c)
        rhs.append(d)
    return csr_matrix((dd,(rr,cc)),shape=(len(rows),N),dtype=np.int64),np.array(rhs)
G,d=matrix(rows,N)
invnorm=1/np.maximum(np.asarray(abs(G).max(axis=1).toarray()).ravel(),1)
normG=G.astype(float).multiply(invnorm[:,None]).tocsr()
print("rank cells and coupling rows:",N,Counter(t for _,_,t in rows),flush=True)

# For the outer branching, R=max a and T=max b must be ATTAINED.
# Among all members with a=R take the smallest trace rank x; among
# members with b=T take the largest rank y. Canonicalizing these two
# witnesses implies prefix_x >= a+R, suffix_y <= 17-y-b-T for EVERY
# remaining type. This works even if neither witness is a product type.
@cache
def hist(x,y):
    ht=np.zeros((N,18,18),np.int32)
    for h,ss in enumerate(good):
        z=((pc[ss]*18+F[x,ss])*18+F[y,ss]).astype(int)
        arr=np.bincount(z,minlength=18**3).reshape(18,18,18)
        ix=np.flatnonzero(lc==h)
        ht[ix]=arr[k[ix],::-1,::-1].cumsum(axis=1).cumsum(axis=2)[:,::-1,::-1]
    return ht

def run(p,q,seconds):
    deadline=min(start+278,time.monotonic()+seconds)
    n=p+q+17
    bench=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(bench)
    r=next(i for i in range(9) if bench[2*i]==B)
    weights=np.array([C(p,int(A))*C(q,int(B0)) for A,B0 in zip(a,b)],np.int64)
    wl=np.array([C(p,A)*C(q,B0) for A,B0 in layers],np.int64)
    assert sum(int(x)*int(v) for x,v in zip(wl,H))<2**62
    # (R,T,x,y) is not in general a zero-top type: R+T can exceed 7.
    jobs=[]; stats=Counter(); logs=[]
    for R in range(min(p,7)+1):
        for T in range(min(q,7)+1):
            for x in range(2*R,18-T):
                for y in range(R,18-2*T):
                    t1=a+R
                    t2=np.maximum(0,k+b+T+y-17)
                    valid=((a<=R)&(b<=T)&(k>=a+R)&(k<=17-b-T)&
                           ((a!=R)|(k>=x))&((b!=T)|(k<=y))&
                           (t1<=np.minimum(k,x))&(t2<=np.minimum(k,y)))
                    # The canonical intersection witness has defects (R,0)
                    # and the canonical union witness has defects (0,T).
                    i,j=ids.get((R,0,x)),ids.get((0,T,y))
                    if i is None or j is None or not valid[i] or not valid[j]:
                        continue
                    ix=np.flatnonzero(valid)
                    caps=np.zeros(N,np.int64)
                    caps[ix]=np.minimum(uni[ix],hist(x,y)[ix,t1[ix],t2[ix]])
                    if not caps[i] or not caps[j]:
                        continue
                    sums=np.zeros(len(H),np.int64)
                    np.add.at(sums,lc,caps)
                    ub=int(wl@np.minimum(sums,H))
                    tag=(R,T,x,y)
                    stats["branches"]+=1
                    if ub<=B:
                        stats["layer"]+=1
                    else:
                        jobs.append((ub,tag,caps,i,j))
    print("case",(n,p,q),"benchmark",B,"extremal-rank branches",stats["branches"],
          "closed by layer counts",stats["layer"],"others",len(jobs),flush=True)

    # Reuse an audited dual from one branch on ALL boxes. This is often
    # much cheaper than solving one LP for each extremal-rank pair.
    duals=[]
    scale=1<<25
    def audit(ylist):
        rem=[int(w)*scale for w in weights]
        fixed=0
        for t,y in ylist:
            terms,z,_=rows[t]
            fixed+=y*z
            for i,c in terms:
                rem[i]-=y*c
        return fixed,rem
    def roof(dual,caps,i,j):
        fixed,rem=dual
        return (fixed+sum(z*int(c) for z,c in zip(rem,caps) if z>0)
                +sum(min(0,rem[z]) for z in {i,j}))//scale

    # Highest coarse bounds first; keep some time for exact closure on
    # individual heavily constrained branches that escape the LP.
    jobs.sort(key=lambda t:-t[0])
    still=[]; remembered=None
    for ub,tag,caps,i,j in jobs:
        if time.monotonic()>deadline-5:
            still.append((ub,tag,caps,i,j))
            continue
        if any(roof(d0,caps,i,j)<=B for d0 in reversed(duals[-20:])):
            stats["reuse"]+=1
            continue
        lo=np.zeros(N); lo[i]=lo[j]=1
        res=linprog(-weights.astype(float),A_ub=normG,b_ub=d*invnorm,
                    bounds=list(zip(lo,caps)),method="highs")
        if not res.success:
            still.append((ub,tag,caps,i,j))
            stats["lp-unresolved"]+=1
            continue
        yy=-res.ineqlin.marginals*invnorm
        dual=[(int(t),round(float(yy[t])*scale)) for t in np.flatnonzero(yy>0)]
        dual=[(t,z) for t,z in dual if z>0]
        exactdual=audit(dual)
        z=roof(exactdual,caps,i,j)
        if remembered is None:
            remembered=(tag,ub-B,z-B)
        if z<=B:
            stats["LP"]+=1
            duals.append(exactdual)
            logs.append([tag,dual])
        else:
            still.append((min(ub,z),tag,caps,i,j))
    print("rank-coupled bounds:",dict(stats),"unresolved",len(still),
          "first branch (R,T,x,y), coarse gain, audited gain:",remembered,
          "largest unresolved gain upper bound",max((x[0]-B for x in still),default=0),
          flush=True)

    # Exact additional shared-cost test on a surviving branch: use all
    # defects in a+b>=6 simultaneously. The other cells keep their
    # certified rank caps. No product- or supplier-window restriction.
    if still and time.monotonic()<start+270:
        core=[(ii,int(s)) for h,ss in enumerate(good) if sum(layers[h])>=6
              for s in ss for ii in [ids[layers[h]+(int(pc[s]),)]] if weights[ii]]
        ci,ss=np.array(core,np.int32).T
        ca,cb,ck=a[ci],b[ci],k[ci]
        P=(F[2*r,ss]>=ca+r)&(ck-F[2*r+1,ss]+cb<=8-r)
        saved=[]
        for old,tag,cap,i,j in sorted(still,key=lambda z:z[0])[:20]:
            R,T,x,y=tag
            ok=((cap[ci]>0)&(F[x,ss]>=ca+R)&(F[y,ss]>=ck+cb+T+y-17))
            I,J=np.flatnonzero(ok&~P),np.flatnonzero(ok&P)
            rr=[];cc=[]
            for pos,ix in enumerate(I):
                mx=np.max(F[:,ss[J]]+F[:,ss[ix],None]-np.arange(18)[:,None],axis=0)
                js=np.flatnonzero(mx<np.maximum(ca[ix]+ca[J],ck[ix]+ck[J]+cb[ix]+cb[J]-17))
                rr.extend([pos]*len(js)); cc.extend(js.tolist())
            wi,wj=weights[ci[I]],weights[ci[J]]
            sc=max(1,(max(int(wi.sum()),int(wj.sum()))+(1<<27)-1)//(1<<27))
            wi0,wj0=wi//sc,wj//sc
            inf=min(int(wi0.sum()),int(wj0.sum()))+1
            ni,nj=len(I),len(J)
            so,si=ni+nj,ni+nj+1
            graph=csr_matrix((np.r_[wi0,wj0,np.full(len(rr),inf,np.int64)],
                              (np.r_[np.full(ni,so),ni+np.arange(nj),np.array(rr,int)],
                               np.r_[np.arange(ni),np.full(nj,si),ni+np.array(cc,int)])),
                             shape=(si+1,si+1))
            ff=maximum_flow(graph,so,si)
            fc=ff.flow.tocoo()
            act=(fc.row<ni)&(fc.col>=ni)&(fc.col<ni+nj)&(fc.data>0)
            flows=[(int(I[h]),int(J[l-ni]),int(z)*sc)
                   for h,l,z in zip(fc.row[act],fc.col[act],fc.data[act])]
            used=Counter()
            for h,l,z in flows:
                used[h]+=z;used[l]+=z
                mx=max(int(v0)+int(w0)-jj for jj,(v0,w0) in
                       enumerate(zip(F[:,ss[h]],F[:,ss[l]])))
                assert mx<max(int(ca[h]+ca[l]),int(ck[h]+ck[l]+cb[h]+cb[l])-17)
            assert all(z<=int(weights[ci[h]]) for h,z in used.items())
            high=int(wi.sum())+int(wj.sum())-sum(z for h,l,z in flows)
            sums=np.zeros(len(H),np.int64)
            np.add.at(sums,lc[el<6],cap[el<6])
            lower=int(wl@np.minimum(sums,H))
            saved.append([tag,lower+high,flows])
        print("20 nearest-to-closing residual boxes: audited shared-cost cuts",
              len(saved),"closed",sum(z<=B for _,z,_ in saved),
              "smallest core+lower gain bound",min(z-B for _,z,_ in saved),flush=True)
    else:
        saved=[]
    with gzip.open(out/f"{p}-{q}.json.gz","wt") as wr:
        json.dump(dict(parameters=[n,p,q],benchmarks=bench,rows=rows,scale=scale,
                       duals=logs,core_cuts=saved,remaining=[t for _,t,*_ in still],
                       statistics=dict(stats)),wr)
    print("elapsed",round(time.monotonic()-start,2),flush=True)

for p,q,secs in [(4,4,85),(20,25,43),(16,20,40),(12,15,37),(8,10,35),(4,5,28)]:
    if time.monotonic()-start>260:
        break
    run(p,q,secs)
```
