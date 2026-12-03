```python
from math import comb, prod
from fractions import Fraction as F
from functools import cache
from itertools import product
from pathlib import Path
import tempfile, time, gzip, json
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

out = Path(tempfile.mkdtemp(prefix="trade-expansion17-", dir="."))
clock = time.monotonic()
print("certificate directory:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(m,t):
    r,e = divmod(m-t,2)
    return (1 << e)*sum(C(m-e,j) for j in range(r+1))

# A product cell loses not just as many members as the normalized
# occupancy of a conflicting outside cell. Partial occupancy expands
# in the biregular conflict graph. Compute its spectrum in exact integers.
@cache
def spectrum(m,k,l,u):
    # Uniform l-subset Y conditioned on |X intersect Y| <= u, |X|=k.
    deg = sum(C(k,i)*C(m-k,l-i) for i in range(u+1))
    assert deg
    ev = []
    for s in range(min(k,l,m-k,m-l)+1):
        a = sum((-1)**(s-j)*C(s,j)*C(k-j,i-j)*C(m-k-s+j,l-i-s+j)
                for i in range(u+1) for j in range(s+1))
        ev.append(F(a,deg))
    assert ev[0]==1
    return tuple(ev)

@cache
def lam(m,k,l,u):
    a,b = spectrum(m,k,l,u),spectrum(m,l,k,u)
    v = [x*y for x,y in zip(a[1:],b[1:])]
    assert all(0<=s<=1 for s in v)
    return max(v,default=F(0))

@cache
def rectangles(m,k,l,v,h,j,lim):
    # Each rectangle consists exclusively of incompatible actual pairs;
    # tensor-product singular value squared is max of the two factors'.
    a0,b0 = max(0,k+l-m),max(0,h+j-v)
    if a0+b0>lim:
        return ()
    return tuple((a,min(h,j,lim-a)) for a in range(a0,min(k,l,lim-b0)+1))

@cache
def pair_ratio(m,k,l,v,h,j,lim):
    rect = rectangles(m,k,l,v,h,j,lim)
    if not rect:
        return None
    return min(max(lam(m,k,l,a),lam(v,h,j,b)) for a,b in rect)

@cache
def self_cap(m,k,v,h,lim):
    best=F(1)
    for a,b in rectangles(m,k,k,v,h,h,lim):
        ea,eb=spectrum(m,k,k,a),spectrum(v,h,h,b)
        eig=min(x*y for x in ea for y in eb)
        if eig>=0:
            best=F(0)
        else:
            best=min(best,-eig/(1-eig))
    return best

# Check the spectral calculation against actual disjointness and
# positive-radius intersection matrices on every small pair of ranks.
for m in range(2,7):
    layers=[[x for x in range(1<<m) if x.bit_count()==k] for k in range(m+1)]
    for k in range(m+1):
        for l in range(k,m+1):
            for u in range(max(0,k+l-m),min(k,l)+1):
                M=np.array([[(x&y).bit_count()<=u for y in layers[l]]
                            for x in layers[k]],dtype=float)
                ss=np.linalg.svd(M,compute_uv=False)
                obs=(ss[1]/ss[0])**2 if len(ss)>1 else 0
                assert abs(float(lam(m,k,l,u))-obs)<1e-9

d=17
S=np.arange(1<<d,dtype=np.int32)
pc=np.fromiter((i.bit_count() for i in range(1<<d)),np.int16)
pref=np.array([pc[S&((1<<j)-1)] for j in range(d+1)])
peak=(2*pref-np.arange(d+1,dtype=np.int16)[:,None]).max(axis=0)

def run(p,q,r,seconds):
    started=time.monotonic()
    stop=min(clock+278,started+seconds)
    n=p+q+17
    m,v=p+2*r,q+16-2*r
    product_splits=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(product_splits)
    cells=list(product(range(m+1),range(2),range(v+1)))
    W0=[C(m,k)*C(v,h) for k,z,h in cells]
    avail=np.zeros(len(cells),np.int64)
    for a in range(min(p,7)+1):
        for b in range(min(7-a,q)+1):
            e=peak>=np.maximum(2*a,2*pc+2*b-d)
            k=p-a+pref[2*r,e]
            z=pref[2*r+1,e]-pref[2*r,e]
            h=pc[e]-pref[2*r+1,e]+b
            ix=((2*k+z)*(v+1)+h).astype(int)
            np.add.at(avail,ix,C(p,a)*C(q,b))
    ix=np.flatnonzero(avail)
    X=[cells[i] for i in ix]
    W=[W0[i] for i in ix]
    H=[int(avail[i]) for i in ix]
    N=len(X)
    pi=[i for i,(k,z,h) in enumerate(X) if k>=p+r and h<=8-r]
    assert sum(W0[i] for i,(k,z,h) in enumerate(cells)
               if k>=p+r and h<=8-r)==B
    pos={x:i for i,x in enumerate(X)}
    for i,(k,z,h) in enumerate(X):
        rank=k+z+h
        limit=max(p,2*rank-n+q)-1-z
        cap=self_cap(m,k,v,h,limit)
        H[i]=min(H[i],cap.numerator*W[i]//cap.denominator)
    monot=[]
    for i,(k,z,h) in enumerate(X):
        for y in ((k+1,z,h-1),(k+1,z-1,h),(k,z+1,h-1)):
            if y in pos:
                monot.append((i,pos[y]))
            elif 0<=y[0]<=m and 0<=y[1]<=1 and 0<=y[2]<=v:
                # A nonempty shifted cell forces a nonempty shifted-to cell.
                H[i]=0
    pairs=[]
    for i,(k,z,h) in enumerate(X):
        if H[i]==0:
            continue
        for j in range(i):
            if H[j]==0:
                continue
            l,t,g=X[j]
            lim=max(p,k+z+h+l+t+g-n+q)-1-min(z,t)
            la=pair_ratio(m,k,l,v,h,g,lim)
            if la is not None:
                pairs.append((i,j,la.numerator,la.denominator))
    print("case",(n,p,q),"benchmark",B,"zero-top available product weight",
          int(avail[[ix[i] for i in pi]].sum()),"cells, conflict pairs, shifts",
          N,len(pairs),len(monot),"spectral setup seconds",round(time.monotonic()-started,2),
          flush=True)
    # f(x) = lambda*(1-x)/(lambda+(1-lambda)*x) is a convex
    # upper bound on the other occupancy; secants over an interval are
    # VALID linear cuts. Integrality is used for branch endpoints.
    esc=1<<20
    def sec(i,j,a,b,lo,hi):
        wi=W[i]; l,u=lo[i],hi[i]
        if not u:
            return None
        if not a:
            if l:
                return (i,0,j,1,0)
            return (i,wi,j,u,u)
        # Exact secant slope magnitude a*b/((a+(b-a)L)(a+(b-a)U)).
        A=a*wi+(b-a)*l
        D=a*wi+(b-a)*u
        den=A*D
        slope=a*b*wi*wi
        # Intercept f(L)+slope*L.
        intercept=a*(wi-l)*D+a*b*wi*l
        # Round coefficient DOWN and right side UP, never in the
        # direction that could exclude a legitimate trade.
        return (i,slope*esc//den,j,esc,(intercept*esc+den-1)//den)
    def propagate(lo,hi):
        old=None
        while old!=(tuple(lo),tuple(hi)):
            old=(tuple(lo),tuple(hi))
            for i,j in monot:
                hi[i]=min(hi[i],W[i]*hi[j]//W[j])
                lo[j]=max(lo[j],(W[j]*lo[i]+W[i]-1)//W[i])
            for i,j,a,b in pairs:
                if lo[i]:
                    hi[j]=min(hi[j],W[j]*a*(W[i]-lo[i])//
                              (a*W[i]+(b-a)*lo[i]))
                if lo[j]:
                    hi[i]=min(hi[i],W[i]*a*(W[j]-lo[j])//
                              (a*W[j]+(b-a)*lo[j]))
            if any(l>h for l,h in zip(lo,hi)):
                return False
        return True
    tree=[]
    frontier=[("",[0]*N,H[:])]
    closed=0
    ceilings=[]
    while frontier and time.monotonic()<stop:
        path,lo,hi=frontier.pop()
        if not propagate(lo,hi):
            tree.append([path,"infeasible"])
            closed+=1
            continue
        rows=[(i,1,j,-1,0) for i,j in monot]
        for i,j,a,b in pairs:
            if hi[i] and hi[j]:
                for s,t in ((i,j),(j,i)):
                    row=sec(s,t,a,b,lo,hi)
                    if row is not None:
                        rows.append(row)
        u,A,vv,D,rhs=map(np.array,zip(*rows))
        norm=np.maximum(np.maximum(np.abs(A),np.abs(D)),1).astype(float)
        ar=np.arange(len(rows))
        mat=coo_matrix((np.r_[A/norm,D/norm],(np.r_[ar,ar],np.r_[u,vv])),
                       shape=(len(rows),N)).tocsr()
        res=linprog(-np.array(W,dtype=float),A_ub=mat,b_ub=rhs/norm,
                    bounds=[(l/w,h/w) for l,h,w in zip(lo,hi,W)],method="highs")
        if not res.success:
            print("LP unresolved; not treated as a prune:",res.message,flush=True)
            tree.append([path,"unresolved-lp"])
            break
        # Convert the LP dual to an independent exact upper bound. A
        # nonzero residual coefficient is maximized over its integer box.
        scale=1<<42
        dual=np.maximum(0,-res.ineqlin.marginals/norm)
        dual_cert=[]
        rem=[w*scale for w in W]
        roof=0
        for t in np.flatnonzero(dual>0):
            y=round(float(dual[t])*scale)
            if not y:
                continue
            i,ai,j,aj,c=rows[t]
            rem[i]-=y*ai
            rem[j]-=y*aj
            roof+=y*c
            dual_cert.append([int(t),int(y)])
        roof=(roof+sum(F(c*(h if c>=0 else l),w)
                       for c,l,h,w in zip(rem,lo,hi,W)))/scale
        upper=roof.numerator//roof.denominator
        if not path or len(tree)<5:
            print("branch",path or "root","certified gain bound",upper-B,
                  "nonzero dual terms",len(dual_cert),flush=True)
        if upper<=B:
            closed+=1
            tree.append([path,"bound",upper,dual_cert])
            continue
        # Split where the current LP solution most strongly violates
        # the nonlinear incompatibility inequality, or on an occupied
        # outside cell if all spectral relaxations are locally tight.
        x=res.x
        best=(-1,None,None)
        for i,j,a,b in pairs:
            viol=x[i]*x[j]-(a/b)*(1-x[i])*(1-x[j])
            if viol<=1e-8:
                continue
            for t,other in ((i,j),(j,i)):
                if lo[t]>=hi[t]:
                    continue
                split=min(hi[t]-1,max(lo[t],int(x[t]*W[t])))
                if not a:
                    split=0 if lo[t]==0 else split
                score=viol*min(W[t],W[other])
                if score>best[0]:
                    best=(score,t,split)
        if best[1] is None:
            options=[t for t in range(N) if hi[t]>lo[t] and t not in pi]
            if not options:
                tree.append([path,"unresolved-fixed-outsiders",upper])
                break
            t=max(options,key=lambda i:(hi[i]-lo[i])*max(x[i],0.01))
            best=(0,t,(hi[t]+lo[t])//2)
        _,t,mid=best
        tree.append([path,"split",int(t),int(mid),upper])
        l2=lo[:]; l2[t]=mid+1
        h1=hi[:]; h1[t]=mid
        frontier.append((path+"1",l2,hi[:]))
        frontier.append((path+"0",lo[:],h1))
        if not path:
            ceilings.append(upper)
    data=dict(parameters=[n,p,q,r],split_counts=product_splits,cells=X,weights=W,
              initial_caps=H,monotone=monot,pairs=pairs,tree=tree,
              pending=[item[0] for item in frontier],scale=1<<42,secant_scale=esc)
    with gzip.open(out/f"{p}-{q}.json.gz","wt") as f:
        json.dump(data,f)
    print("zero-top status",(p,q),"decisions",sum(row[1]=="split" for row in tree),
          "certified leaves",closed,"open",len(frontier)+sum("unresolved" in row[1] for row in tree),
          "time",round(time.monotonic()-started,2),flush=True)

run(4,4,4,175)
for p,q,r in [(8,10,3),(4,5,3),(2,2,4)]:
    if time.monotonic()-clock<252:
        run(p,q,r,32)
```
