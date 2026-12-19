```python
from functools import cache
from math import comb
from pathlib import Path
from collections import Counter
import gzip, json, tempfile, time
import numpy as np
from scipy.optimize import linprog

# Test the original zero-top slice LP across the entire reported parameter
# rectangle. A primal witness is checked even against product LOWER bounds
# on every RHS. A dual exclusion is checked only against independently
# certified UPPER bounds. Neither kind of certificate is a family.
work = Path(tempfile.mkdtemp(prefix="rectangle-slices17-"))
start = time.monotonic()

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if not t:
        return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def best(s,p,q):
    if min(p,q)==0:
        return K(2*s+1+p+q,max(p,q))
    return 2*max(L(p+2*r,r)*L(q+2*(s-r),s-r) for r in range(s+1))

# Rebuild the smaller-instance bounds without needing any earlier /tmp path.
U, P = {}, {}
for s in range(9):
    d,m = 2*s+1,91-s
    P[s] = np.array([[best(s,p,q) for q in range(m+1)] for p in range(m+1)],
                    dtype=np.int64)
    S = P[s].copy()
    for r in range(s+1):
        t=s-r
        X=list(range(2*r,m+2*r+1)); Y=list(range(2*t+1,m+2*t+2))
        A=np.outer([L(x,r) for x in X],[L(y,t) for y in Y])
        for i in range(r+1):
            A+=np.maximum(np.outer([C(x-1,i-1) for x in X],[C(y,t+1) for y in Y]),
                          np.outer([C(x,i) for x in X],[C(y-1,t) for y in Y]))
        A[:max(2,r),:]=0
        A[:,:max(2,t)]=0
        S=np.maximum(S,np.maximum(A,A.T))
    raw=np.array([[K(d+p+q,max(p,q)) if min(p,q)==0 else
                   K(d+p+q-1,max(p,q)) if min(p,q)==1 else
                   min(1<<60,K(d+p+q,p+q),
                       (K(d+p+q,p)*K(d+p+q,q))>>(d+p+q))
                   for q in range(m+1)] for p in range(m+1)],dtype=np.int64)
    z=np.arange(1<<d,dtype=np.int32)
    k=np.zeros(len(z),dtype=np.int16); peak=k.copy()
    for j in range(1,d+1):
        k+=(z>>(j-1))&1
        np.maximum(peak,2*k-j,out=peak)
    H=np.zeros((s+1,s+1),dtype=np.int64)
    Hfloor=H.copy()
    for a in range(s):
        for b in range(s-a):
            cnt=int(np.count_nonzero((peak>=2*a)&(peak>=2*k+2*b-d)))
            h=K(d,2*max(a,b)) if min(a,b)==0 else int(U[s-a-b][2*a,2*b])
            H[a,b]=min(cnt,h)
            Hfloor[a,b]=min(cnt,best(s-a-b,2*a,2*b))
    T=np.array([[C(x,i) for i in range(s+1)] for x in range(m+1)],dtype=np.int64)
    F={}
    for defect in range(s,-1,-1):
        for u in range(defect+1):
            v=defect-u
            nx,ny=m-u+1,m-v+1
            box=T[:nx,:s+1-u]@H[u:,v:]@T[:ny,:s+1-v].T
            rhs=U[s-defect][2*u:2*u+nx,2*v:2*v+ny] if defect else raw
            tab=np.minimum(box,rhs) if defect<s or not s else box
            if defect<s:
                left,right=F[u+1,v],F[u,v+1]
                for x in range(nx):
                    if x:
                        tab[x]=np.minimum(tab[x],tab[x-1]+left[x-1])
                    dist=np.r_[np.int64(0),np.cumsum(right[x],dtype=np.int64)]
                    tab[x]=dist+np.minimum.accumulate(tab[x]-dist)
            F[u,v]=tab
    U[s]=np.minimum(raw,np.maximum(S,F[0,0]))
    assert np.all(U[s]>=P[s]) and np.array_equal(U[s],U[s].T)

assert int(U[8][4,4])==1670482
assert not np.any(S>P[8])
np.savez_compressed(work/"independent.npz",**{f"U{s}":x for s,x in U.items()},
                    H=H,Hfloor=Hfloor,zero_tree=F[0,0])
cells=[(a,b) for a in range(8) for b in range(8-a)]
ia,ib=np.array(cells).T
T=np.array([[C(x,i) for i in range(8)] for x in range(84)],dtype=np.int64)
uv=cells
# The sum of nonnegative terms in every exact matrix product fits int64.
assert sum(C(83,a)*C(83,b)*int(H[a,b]) for a,b in cells)<2**63

def blocks(p,q,tables):
    out=[]
    for u,v in uv:
        nx,ny=p-u+1,q-v+1
        if min(nx,ny)<=0:
            continue
        r=tables[8-u-v][2*u:2*u+nx,2*v:2*v+ny]
        out.append((u,v,nx,ny,r))
    return out

@cache
def row(tag):
    x,y,u,v=tag
    return tuple(C(x,a-u)*C(y,b-v) for a,b in cells)

def height(tag,tables):
    x,y,u,v=tag
    return int(tables[8-u-v][x+2*u,y+2*v])

def mat(x,integer):
    a=np.zeros((8,8),dtype=np.int64 if integer else float)
    a[ia,ib]=x
    return a

def separate(p,q,x,bs,exact=False):
    a=mat(x,exact)
    bad=[]
    for u,v,nx,ny,rhs in bs:
        lhs=T[:nx,:8-u]@a[u:,v:]@T[:ny,:8-v].T
        if exact:
            diff=lhs-rhs
            if not (u or v): diff[-1,-1]=0
            if np.any(diff>0):
                return False
        else:
            rel=lhs/rhs-1
            if not (u or v): rel[-1,-1]=0
            pos=int(rel.argmax())
            violation=float(rel.flat[pos])
            if violation>2e-10:
                xx,yy=divmod(pos,ny)
                bad.append((violation,(xx,yy,u,v)))
    return True if exact else [tag for _,tag in sorted(bad,reverse=True)[:12]]

den=1<<30
warm={}
def run(p,q,floor):
    base=int(P[8][p,q])
    tables=P if floor else U
    bs=blocks(p,q,tables)
    cap=[int((Hfloor if floor else H)[a,b]) if a<=p and b<=q else 0 for a,b in cells]
    truecap=[int(H[a,b]) if a<=p and b<=q else 0 for a,b in cells]
    w=[C(p,a)*C(q,b) for a,b in cells]
    cw=np.asarray(cap,dtype=float)*w/base
    active={}
    for key in [(p-1,q,floor),(p,q-1,floor),(p-1,q-1,floor),(p,q,True)]:
        for tag in warm.get(key,()):
            x,y,u,v=tag
            if x+u<=p and y+v<=q and tag!=(p,q,0,0):
                active[tag]=None
    # Fixed endpoints for directional one-bit and one-block slices.
    for u,v in uv:
        if u>p or v>q: continue
        for x,y in ((p-u,q-v),(0,q-v),(p-u,0),(0,0)):
            if (x,y,u,v)!=(p,q,0,0): active[x,y,u,v]=None
    if p: active[p-1,q,0,0]=None
    if q: active[p,q-1,0,0]=None
    bestdual=None
    for it in range(45):
        tags=list(active)
        hh=np.array([height(t,tables) for t in tags],dtype=float)
        aa=np.array([row(t) for t in tags],dtype=float)*cap/hh[:,None]
        res=linprog(-cw,A_ub=aa,b_ub=np.ones(len(tags)),bounds=(0,1),
                    method="highs-ds")
        assert res.success,res.message
        xx=res.x*np.asarray(cap)
        dual=[]
        for tag,z,h in zip(tags,-res.ineqlin.marginals,hh):
            if z>0:
                n=round(float(z)*base/h*den)
                if n>0: dual.append((tag,n))
        warm[p,q,floor]=[tag for tag,n in dual]
        # Verify the original, weaker system even if the solver was run
        # on product floors. Complete any uncovered coefficient by a box.
        cov=[0]*len(w)
        num=0
        for tag,n in dual:
            num+=n*height(tag,U)
            for i,c in enumerate(row(tag)): cov[i]+=n*c
        num+=sum(max(0,den*wi-ci)*h for wi,ci,h in zip(w,cov,truecap))
        if bestdual is None or num<bestdual[0]:
            bestdual=(num,dual)
        if num<den*(base+1):
            return "excluded",{"num":num,"den":den,"dual":dual}
        if floor:
            xi=[max(0,min(c,int(np.floor(t+1e-8)))) for t,c in zip(xx,cap)]
            val=sum(wi*t for wi,t in zip(w,xi))
            if val>base and separate(p,q,xi,bs,True):
                return "cannot-exclude",{"x":xi,"weight":val}
        new=[tag for tag in separate(p,q,xx,bs) if tag not in active]
        if not new: break
        active.update(dict.fromkeys(new))
    return "undecided",{"num":bestdual[0],"den":den,"dual":bestdual[1]}

pending=[(p,q) for q in range(2,84) for p in range(2,q+1) if U[8][p,q]>P[8][p,q]]
# Stratify instead of testing only a short initial range if time runs out.
ordered=[pair for residue in range(8) for pair in pending if pair[1]%8==residue]
ordered=[(4,4)]+[pair for pair in ordered if pair!=(4,4)]
cnt=Counter()
examples={}
with gzip.open(work/"zero-certificates.jsonl.gz","wt") as f:
    for p,q in ordered:
        status,cert=run(p,q,True)
        if status=="undecided":
            status,cert=run(p,q,False)
        cnt[status]+=1
        if len(examples.setdefault(status,[]))<10:
            examples[status].append((p,q))
        f.write(json.dumps([p,q,status,cert],separators=(",",":"))+"\n")
        if (p,q)==(4,4):
            print("Target",status,"B",int(P[8][p,q]),"certificate",cert,flush=True)
        if sum(cnt.values())%250==0:
            print("processed",sum(cnt.values()),dict(cnt),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>248: break
print("Rectangle 3403; independently decided before LP",3403-len(pending),
      "LP-tested",sum(cnt.values()),"of",len(pending),"outcomes",dict(cnt),
      "untested",len(pending)-sum(cnt.values()),"examples",examples,
      "archive",str(work),flush=True)
```
