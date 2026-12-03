```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import defaultdict, Counter
import numpy as np
from scipy.optimize import linprog
import base64, zlib, struct, time

start=time.monotonic()
def C(n,i): return comb(n,i) if 0<=i<=n else 0
@cache
def L(n,r): return sum(C(n,i) for i in range(r+1))
@cache
def product(p,q,s):
    if min(p,q)==0: return 2*L(max(p,q)+2*s,s)
    return max(2*L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))

layers=[(a,b) for a in range(6) for b in range(6-a)]
H=np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
            1588,370,98,18,598,112,18,158,22,26],dtype=np.int64)
def rank_cap(a,b,k):
    t=max(2*a,2*k-13+2*b)
    if t>k: return 0
    if t<=max(0,2*k-13): return C(13,k)
    return max(sum(C(t+2*i,j)*C(13-t-2*i,k-j) for j in range(t+i,k+1))
               for i in range(min(k-t,(13-t)//2)+1))
G=np.array([[rank_cap(a,b,k) for k in range(14)] for a,b in layers])
J=np.arange(14,dtype=np.int16)
pr=np.array([[(S&((1<<j)-1)).bit_count() for j in range(14)]
             for S in range(8192)],dtype=np.int16)
ks=pr[:,-1]; peak=(2*pr-J).max(axis=1)
ss=[]; ids=[]
for i,(a,b) in enumerate(layers):
    ix=np.flatnonzero(peak>=np.maximum(2*a,2*ks+2*b-13))
    ss.extend(ix); ids.extend([i]*len(ix))
ids=np.array(ids); P=pr[np.array(ss)].T.copy(); K=P[-1]
A,D=np.array(layers,dtype=np.int16)[ids].T
Z=13-J[:,None]-K+P; cell=14*ids+K
def profile(mask):
    sizes=np.bincount(cell[mask],minlength=294).reshape(-1,14)
    return np.minimum(H,np.minimum(G,sizes).sum(axis=1))

ab=np.array([(p,q) for p in range(2,487) for q in range(p,487)],dtype=np.int64)
ch=np.array([[C(n,i) for i in range(7)] for n in range(487)],dtype=np.int64)
ls=np.array([[L(n+2*i,i) for i in range(7)] for n in range(487)],dtype=np.int64)
p,q=ab.T
ww=np.stack([ch[p,a]*ch[q,b] for a,b in layers],axis=1)
bb=(2*ls[p]*ls[q,::-1]).max(axis=1)
ix=np.flatnonzero(ww@H>bb)
ab,w,best=ab[ix],ww[ix],bb[ix]; p,q=ab.T
del ww
keys=[]; caps=[]; live=defaultdict(list)
for U in range(6):
    for V in range(6):
        base=(A<=U)&(D<=V)&(K>=A+U)&(K<=13-D-V)
        for jj in np.unique(K[base&(A==U)]):
            j=int(jj)
            m=base&((A<U)|(K>=j))&(P[j]>=A+U)&(Z[j]>=D)
            for ll in np.unique(K[m&(D==V)]):
                ell=int(ll)
                v=m&((D<V)|(K<=ell))&(P[ell]>=A)&(Z[ell]>=D+V)
                if not ((v&(A==U)&(K==j)).any() and (v&(D==V)&(K==ell)).any()):
                    continue
                cap=profile(v)
                keep=np.flatnonzero((p>=U)&(q>=V)&(w@cap>best))
                if len(keep):
                    pos=len(keys)
                    keys.append((U,V,j,ell)); caps.append(cap)
                    for i in keep: live[int(i)].append(pos)
caps=np.array(caps)
assert len(live)==380 and sum(map(len,live.values()))==9516

# z_ab = number of selected middle traces in layer (a,b). For ANY
# u,v,m,n >= 0, 1<=u+v<=5, construct a family on m+13+n points:
# use the selected traces in layer (u+i,v+j) with all choices of i
# omissions on the left m points and j inclusions on the right n.
# Their prefix witnesses guarantee m+2u shared ones and n+2v shared
# zeros, so this sum has an upper bound at slack 13-2u-2v <= 11.
# This couples different layers; no simultaneous attainment of their
# individual maxima is assumed. The d=11 translated bounds are
# conditional on the supplied previous d=11 result.
rows=[]; rhs=[]; descriptions=[]
for u,v in layers:
    if u+v==0: continue
    grid=(0,1,2,3,4,6,9,14,22,36,60) if u+v<=2 else (0,1,3,7,16,36)
    for m in grid:
        for n in grid:
            row=[C(m,a-u)*C(n,b-v) for a,b in layers]
            bnd=product(m+2*u,n+2*v,6-u-v)
            if sum(int(h)*x for h,x in zip(H,row))<=bnd: continue
            rows.append(row); rhs.append(bnd); descriptions.append((u,v,m,n))
R=np.array(rows,dtype=np.int64); rhs=np.array(rhs,dtype=np.int64)
# Row filtering only removes redundant inequalities for this relaxation.
print("translated layer inequalities:",len(R),"initial live pairs/leaves:",len(live),9516,flush=True)
RR=R.astype(float)*H[None,:]/rhs[:,None]
den=10**8
record=bytearray()
def vint(x):
    x=int(x)
    while x>=128:
        record.append((x&127)|128); x>>=7
    record.append(x)
def pair_order(i):
    x,y=map(int,ab[i])
    vv=sorted((2*L(x+2*r,r)*L(y+12-2*r,6-r) for r in range(7)),reverse=True)
    return Fraction(vv[0]-vv[1],vv[0]),x,y

remaining={}; solves=0; reused=0; finished=0; certs=0
for i in sorted(live,key=pair_order):
    loc=np.array(live[i],dtype=int)
    W=w[i]; B=int(best[i]); cp=caps[loc]
    ub=cp@W
    # Sparse positive duals discovered at one node can be tested, with
    # the exact cap of another node, without another optimization.
    pending=np.ones(len(loc),dtype=bool)
    tried=np.zeros(len(loc),dtype=bool)
    while (pending&~tried).any():
        k=int(np.argmax(np.where(pending&~tried,ub,-1)))
        tried[k]=True
        rr=linprog(-W.astype(float)*H/B,A_ub=RR,b_ub=np.ones(len(RR)),
                   bounds=list(zip(np.zeros(len(H)),cp[k]/H)),method="highs")
        assert rr.success,rr.message
        solves+=1
        Y=-rr.ineqlin.marginals
        support=np.flatnonzero(Y>1e-10)
        lam=[round(float(Y[t])*B*den/int(rhs[t])) for t in support]
        terms=[(int(t),z) for t,z in zip(support,lam) if z>0]
        if not terms: continue
        # ONLY this Python-integer dual calculation can certify a leaf.
        fee=sum(z*int(rhs[t]) for t,z in terms)
        resid=[max(0,den*int(v)-sum(z*int(R[t,j]) for t,z in terms))
               for j,v in enumerate(W)]
        # Magnitudes on the 380 residual pairs are small; check before
        # using int64 vectorization for the resulting exact dot products.
        assert fee+sum(int(h)*v for h,v in zip(H,resid)) < 2**63
        new=(fee+cp@np.array(resid,dtype=np.int64))//den
        ub=np.minimum(ub,new)
        done=np.flatnonzero(pending&(new<=B))
        if done.size:
            certs+=1; reused+=max(0,len(done)-1)
            x,y=map(int,ab[i])
            for t in (x,y,len(terms)): vint(t)
            for t,z in terms:
                for a in descriptions[t]: vint(a)
                vint(z)
            vint(len(done))
            for z in done:
                for a in keys[int(loc[z])]: vint(a)
            pending[done]=False
    if pending.any():
        remaining[i]=[(keys[int(loc[k])],int(ub[k])) for k in np.flatnonzero(pending)]
    finished+=1
    if finished in (10,100,250):
        print("progress pairs,LPs,unresolved leaves:",finished,solves,
              sum(map(len,remaining.values())),flush=True)
    if time.monotonic()-start>252:
        break
print("processed pairs, LP solves, successful duals, reused leaves:",
      finished,solves,certs,reused)
print("remaining processed pairs/leaves:",len(remaining),sum(map(len,remaining.values())),
      "unprocessed pairs:",len(live)-finished)
for i in sorted(remaining,key=pair_order)[:18]:
    print("open p,q,B,node count,worst (upper,key):",*map(int,ab[i]),int(best[i]),
          len(remaining[i]),max((v,k) for k,v in remaining[i]))
# Each certificate stores p,q,number of terms, then (u,v,m,n,lambda)
# per term, followed by number of covered quads and the quads themselves.
# The residual coefficient is charged to that quad's caps. The code
# generating the stream is also a replay recipe if the stream is long.
encoded=base64.b85encode(zlib.compress(record,9)).decode()
print("base85 certificate length:",len(encoded))
if len(encoded)<=18000:
    print("unsigned LEB128, zlib/base85:",encoded)
else:
    # Preserve the complete byte stream locally if runs share a workspace.
    import tempfile
    with tempfile.NamedTemporaryFile(prefix="slack13-layer-duals-",suffix=".zlib",delete=False) as f:
        f.write(zlib.compress(record,9))
        print("full replay certificate:",f.name)
```
