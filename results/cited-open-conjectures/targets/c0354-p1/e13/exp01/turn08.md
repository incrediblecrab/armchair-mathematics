```python
from functools import cache
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
from collections import Counter
import gzip, json, tempfile, time
import numpy as np
from scipy.optimize import linprog

# Feed the certified slice LP bounds back into the RHS tables, in increasing
# slack and then increasing q,p. In a zero-defect slice of a zero-top branch
# the middle trace and (a,b) do not change: its RHS may use Z, not just M.
out = Path(tempfile.mkdtemp(prefix="recursive-slices17-"))
start = time.monotonic()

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
    return (1 << e)*L(t+2*r,r)

@cache
def benchmark(s,p,q):
    if min(p,q) == 0:
        return K(2*s+1+p+q,max(p,q))
    return 2*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))

def analytic(s,p,q):
    n=2*s+1+p+q
    if min(p,q)==0: return K(n,max(p,q))
    if min(p,q)==1: return K(n-1,max(p,q))
    return min(K(n,p+q),(K(n,p)*K(n,q)) >> n)

def singles(s,m,B):
    A=B.copy()
    for r in range(s+1):
        t=s-r
        X=range(2*r,m+2*r+1)
        Y=range(2*t+1,m+2*t+2)
        v=np.outer([L(x,r) for x in X],[L(y,t) for y in Y])
        for i in range(r+1):
            v+=np.maximum(np.outer([C(x-1,i-1) for x in X],[C(y,t+1) for y in Y]),
                          np.outer([C(x,i) for x in X],[C(y-1,t) for y in Y]))
        v[:max(2,r)]=0
        v[:,:max(2,t)]=0
        A=np.maximum(A,np.maximum(v,v.T))
    return A

oldpath=Path("/tmp/rectangle-slices17-xw5_dat4/zero-certificates.jsonl.gz")
oldlive=set()
oldproof=set()
if oldpath.is_file():
    with gzip.open(oldpath,"rt") as f:
        for ln in f:
            p,q,status,_=json.loads(ln)
            (oldproof if status=="excluded" else oldlive).add((p,q))

M,Z,BB={},{},{}
archive=gzip.open(out/"certificates.jsonl.gz","wt")
def record(obj):
    archive.write(json.dumps(obj,separators=(",",":"))+"\n")

def stage(s):
    d,m=2*s+1,91-s
    B=BB[s]=np.array([[benchmark(s,p,q) for q in range(m+1)]
                       for p in range(m+1)],dtype=np.int64)
    R=np.array([[analytic(s,p,q) for q in range(m+1)] for p in range(m+1)],
               dtype=np.int64)
    S=singles(s,m,B)
    assert np.array_equal(S,B)
    cells=[(a,b) for a in range(s) for b in range(s-a)]
    H=np.zeros((s+1,s+1),dtype=np.int64)
    masks=np.arange(1<<d,dtype=np.int32)
    k=np.zeros(len(masks),dtype=np.int16)
    peak=k.copy()
    for j in range(1,d+1):
        k+=(masks>>(j-1))&1
        np.maximum(peak,2*k-j,out=peak)
    for a,b in cells:
        eligible=int(np.count_nonzero((peak>=2*a)&(peak>=2*k+2*b-d)))
        bound=K(d,2*max(a,b)) if min(a,b)==0 else int(M[s-a-b][2*a,2*b])
        H[a,b]=min(eligible,bound)
    T=np.array([[C(x,k) for k in range(s+1)] for x in range(m+1)],
               dtype=np.int64)
    assert sum(C(m,a)*C(m,b)*int(H[a,b]) for a,b in cells)<2**60
    # Adaptive Pascal duals first, always with the newly certified lower slacks.
    trees={}
    for defect in range(s,-1,-1):
        for u in range(defect+1):
            v=defect-u
            nx,ny=m-u+1,m-v+1
            box=T[:nx,:s+1-u]@H[u:,v:]@T[:ny,:s+1-v].T
            tab=box.copy()
            if defect<s:
                if defect:
                    tab=np.minimum(tab,M[s-defect][2*u:2*u+nx,2*v:2*v+ny])
                else:
                    tab=np.minimum(tab,R)
                left,right=trees[u+1,v],trees[u,v+1]
                for x in range(nx):
                    if x: tab[x]=np.minimum(tab[x],tab[x-1]+left[x-1])
                    dist=np.r_[np.int64(0),np.cumsum(right[x],dtype=np.int64)]
                    assert dist[-1]<2**62
                    tab[x]=dist+np.minimum.accumulate(tab[x]-dist)
            trees[u,v]=tab
    z=Z[s]=trees[0,0].copy()
    M[s]=np.minimum(R,np.maximum(B,z))
    domain=np.triu(np.ones(B.shape,dtype=bool))
    domain[:2]=False
    pre=int(np.count_nonzero(domain&(M[s]>B)))
    if not pre:
        print("slack",d,"initial and final live 0",flush=True)
        return
    aa,bb=np.array(cells).T
    cap=[int(H[a,b]) for a,b in cells]
    cf=np.array(cap,dtype=float)
    warm={}
    @cache
    def coeff(tag):
        x,y,u,v=tag
        return tuple(C(x,a-u)*C(y,b-v) for a,b in cells)
    def height(tag):
        x,y,u,v=tag
        return int(M[s-u-v][x+2*u,y+2*v]) if u+v else int(z[x,y])
    stats=Counter()
    stage_start=time.monotonic()
    stage_budget={2:5,3:8,4:12,5:18,6:28,7:45,8:108}.get(s,0)
    for q in range(2,m+1):
        for p in range(2,q+1):
            base=int(B[p,q])
            if M[s][p,q]<=base: continue
            best=min(int(z[p,q]),int(z[p-1,q])+int(M[s-1][p+1,q]),
                     int(z[p,q-1])+int(M[s-1][p,q+1]))
            treebest=best
            if (best>base and time.monotonic()-stage_start<stage_budget
                    and time.monotonic()-start<258):
                stats["LP"]+=1
                w=[C(p,a)*C(q,b) for a,b in cells]
                objective=np.array(w)*cf/base
                active={}
                for key in ((p-1,q),(p,q-1),(p-1,q-1)):
                    for tag in warm.get(key,()):
                        x,y,u,v=tag
                        if x+u<=p and y+v<=q and tag!=(p,q,0,0):
                            active[tag]=None
                blocks=[]
                for u,v in cells:
                    nx,ny=p-u+1,q-v+1
                    if min(nx,ny)<=0: continue
                    sub=(M[s-u-v][2*u:2*u+nx,2*v:2*v+ny] if u+v
                         else z[:nx,:ny])
                    blocks.append((u,v,nx,ny,sub))
                    for x,y in ((nx-1,ny-1),(0,ny-1),(nx-1,0),(0,0)):
                        if (x,y,u,v)!=(p,q,0,0): active[x,y,u,v]=None
                active[p-1,q,0,0]=None
                active[p,q-1,0,0]=None
                win=None
                for it in range(20):
                    tags=list(active)
                    hh=[height(t) for t in tags]
                    assert min(hh)>0
                    A=np.asarray([coeff(t) for t in tags],dtype=float)*cf/np.asarray(hh)[:,None]
                    res=linprog(-objective,A_ub=A,b_ub=np.ones(len(tags)),bounds=(0,1),
                                method="highs-ds")
                    assert res.success,res.message
                    dual=[(t,Fraction(float(y)*base/h).limit_denominator(10**6))
                          for t,y,h in zip(tags,-res.ineqlin.marginals,hh) if y>0]
                    dual=[(t,f) for t,f in dual if f>0]
                    den=lcm(*(f.denominator for _,f in dual))
                    cov=[0]*len(w)
                    num=0
                    for t,f in dual:
                        n=f.numerator*(den//f.denominator)
                        num+=n*height(t)
                        for i,c in enumerate(coeff(t)):
                            if c: cov[i]+=n*c
                    num+=sum(max(0,den*wi-ci)*h for wi,ci,h in zip(w,cov,cap))
                    h=num//den
                    if h<best:
                        best=h
                        win=[(t,str(f)) for t,f in dual]
                    warm[p,q]=[t for t,f in dual]
                    if best<=base: break
                    counts=np.zeros((s+1,s+1))
                    counts[aa,bb]=res.x*cf
                    bad=[]
                    for u,v,nx,ny,sub in blocks:
                        ratio=(T[:nx,:s+1-u]@counts[u:,v:]@T[:ny,:s+1-v].T)/sub
                        if not (u or v): ratio[-1,-1]=0
                        hidx=int(ratio.argmax())
                        if ratio.flat[hidx]>1+1e-9:
                            x,y=divmod(hidx,ny)
                            if (x,y,u,v) not in active:
                                bad.append((ratio.flat[hidx],(x,y,u,v)))
                    if not bad: break
                    for _,tag in sorted(bad,reverse=True)[:12]: active[tag]=None
                if win is not None:
                    record([s,p,q,best,win])
                    stats["improved dual"]+=1
                    if treebest>base>=best: stats["LP exclusions"]+=1
            elif best<=base:
                stats["one-bit exclusions"]+=1
            z[p,q]=z[q,p]=best
            M[s][p,q]=M[s][q,p]=min(int(R[p,q]),max(base,best))
    assert np.all(M[s]>=B) and np.array_equal(z,z.T)
    final=int(np.count_nonzero(domain&(M[s]>B)))
    print("slack",d,"q limit",m,"live before/after same-slack LP sweep",pre,final,
          dict(stats),"seconds",round(time.monotonic()-stage_start,1),flush=True)
    if s==8:
        print("Target: zero-top certified upper",int(z[4,4]),"B",int(B[4,4]),
              "H values",[(a,b,int(H[a,b])) for a,b in cells if 0<a<=b],flush=True)

for s in range(9): stage(s)
archive.close()
live={(p,q) for q in range(2,84) for p in range(2,q+1) if M[8][p,q]>BB[8][p,q]}
print("Final: certified products",3403-len(live),"residual",len(live),
      "of the 3403-pair superset",flush=True)
if oldlive:
    print("New exclusions over Turn 7",len(oldlive-live),
          "first 30",sorted(oldlive-live,key=lambda pq:(pq[1],pq[0]))[:30],
          "remaining after intersecting both live lists",len(live&oldlive),flush=True)
(out/"residual.json").write_text(json.dumps(sorted(live)))
np.savez_compressed(out/"tables.npz",**{f"M{s}":v for s,v in M.items()},
                    **{f"Z{s}":v for s,v in Z.items()})
print("Archive",str(out),"elapsed",round(time.monotonic()-start,1),flush=True)
```
