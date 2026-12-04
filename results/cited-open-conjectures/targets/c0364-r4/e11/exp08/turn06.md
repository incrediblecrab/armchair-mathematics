```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import numpy as np
from sympy import Matrix

# Cover unbounded widths by simplicial cones in width coordinates
# (a,u-v,v,b,w-z,z). Reduce each positive ray coefficient modulo 1
# into (0,1], keeping zero coefficients zero. This preserves the open
# simplex face and subtracts a nonnegative integral sum of feasible rays.
@lru_cache(None)
def lr(A,B,C):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)):
        return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    val,used={},[0]*len(B)
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for t in range(val.get((i-1,j),-1)+1,val.get((i,j+1),len(B)-1)+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]):
                continue
            used[t]+=1
            val[i,j]=t
            ans+=rec(k+1)
            used[t]-=1
            del val[i,j]
        return ans
    return rec(0)

horn=[]
for r in range(1,6):
    subs=list(combinations(range(6),r))
    parts=[tuple(6-r+j-i for j,i in enumerate(I)) for I in subs]
    pairs={}
    for i,A in enumerate(parts):
        for j,B in enumerate(parts):
            for C in parts:
                if lr(A,B,C):
                    pairs.setdefault(C,[]).append((i,j))
    ix=[(i,j,k,n) for C,P in pairs.items() for i,j in P
        for k,n in pairs[tuple(6-r-x for x in reversed(C))]]
    H=np.array([[sum(i<h for i in I) for h in range(7)] for I in subs])
    horn.append((r,H[np.array(ix)]))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def prim(x):
    g=gcd(*x)
    return tuple(v//g for v in x) if g else tuple(x)
eye=[tuple(int(i==j) for j in range(6)) for i in range(6)]

def cones(P,Q):
    p,q=P
    s,t=Q
    h=(2,p,p+q,2,s,s+t)
    cand=set()
    for r,H in horn:
        arr=r*np.array(h)-6*H[:,(0,1,1,2,3,3),h]
        cand.update(prim(row) for row in np.unique(arr,axis=0).tolist() if min(row)<0)
    rows=[]
    for row in sorted(cand,key=lambda x:(sum(x),x)):
        if not any(all(v<=w for v,w in zip(old,row)) for old in rows):
            rows.append(row)
    rays={x:63^(1<<i) for i,x in enumerate(eye)}
    for t,row in enumerate(rows,6):
        vals={x:dot(x,row) for x in rays}
        pos=[x for x in rays if vals[x]>0]
        neg=[x for x in rays if vals[x]<0]
        new={x:m|((1<<t) if vals[x]==0 else 0)
             for x,m in rays.items() if vals[x]>=0}
        for x in pos:
            for y in neg:
                common=rays[x]&rays[y]
                if any(m&common==common for z,m in rays.items() if z not in (x,y)):
                    continue
                z=prim([vals[x]*v-vals[y]*u for u,v in zip(x,y)])
                new[z]=common|(1<<t)
        rays=new
    R=list(rays)
    masks={sum(1<<j for j,x in enumerate(R) if dot(x,row)==0) for row in eye+rows}
    @lru_cache(None)
    def tri(face):
        apex=face&-face
        if apex==face:
            return (face,)
        fs=[]
        for f in sorted({face&m for m in masks if 0<(face&m)<face},
                        key=int.bit_count,reverse=True):
            if not any(f&g==f for g in fs):
                fs.append(f)
        return tuple(apex|s for f in fs if not f&apex for s in tri(f))
    out=[]
    for x in R:
        k=6//gcd(6,dot(h,x))
        out.append(tuple(k*v for v in x)+(k*dot(h,x)//6,))
    return out,tri((1<<len(R))-1)

def representatives(R,sims):
    out=set()
    indices=Counter()
    for sim in sims:
        U=np.array([v for j,v in enumerate(R) if sim>>j&1],dtype=np.int64)
        k=len(U)
        # In Z^7, including L as a coordinate, the gcd of maximal minors
        # is the index in the saturated span, also bounding denominators.
        M=Matrix(U.tolist())
        n=0
        for J in combinations(range(7),k):
            n=gcd(n,int(M[:,J].det(method="domain-ge")))
            if n==1:
                break
        assert n>0
        indices[n]+=1
        residues=0
        for c in product(range(n),repeat=k):
            v=np.array(c,dtype=np.int64)@U
            if (v%n).any():
                continue
            residues+=1
            offsets=[v//n]
            for j in range(k):
                if c[j]==0:
                    offsets += [x+U[j] for x in offsets]
            out.update(tuple(x.tolist()) for x in offsets if min(x[:6])>0)
        assert residues==n
    return out,indices

def channel(E,U,V,p,q):
    h=p+q
    x=E[0]-np.maximum(U,E[1])
    y=np.minimum(E[p],U)-np.maximum(V,E[p+1])
    z=np.minimum(E[h],V)-(E[h+1] if h<5 else 0)
    T=x+y+z
    return ((x>=0)&(y>=0)&(z>=0)&(T%2==0)&(2*np.maximum(np.maximum(x,y),z)<=T))

def labels(Y,P,Q,m,listing=False):
    a,d,v,b,e,z,L=[m*x for x in Y]
    u,w=d+v,e+z
    p,q=P
    s,t=Q
    def box(a,u,p,v,q):
        f=[u]*p+[v]*q+[0]*(6-p-q)
        return (sum(f)+2*a,
                [max(f[k],a+f[k+4] if k<2 else 0) for k in range(6)],
                [min(f[k]+a,f[k-2] if k>=2 else f[k]+a) for k in range(6)])
    S,l,h=box(a,u,p,v,q)
    T,ll,hh=box(b,w,s,z,t)
    assert S+T==6*L
    lo=[max(x,L-y) for x,y in zip(l,hh[::-1])]
    hi=[min(x,L-y) for x,y in zip(h,ll[::-1])]
    widths=[y-x for x,y in zip(lo,hi)]
    if min(widths)<0:
        return [] if listing else 0
    pivot=max(range(6),key=widths.__getitem__)
    vary=[k for k in range(6) if widths[k] and k!=pivot]
    N=1
    for k in vary:
        N*=widths[k]+1
    count,ans=0,[]
    for start in range(0,N,65536):
        ids=np.arange(start,min(start+65536,N),dtype=np.int64)
        E=np.broadcast_to(np.array(lo,dtype=np.int32)[:,None],(6,len(ids))).copy()
        for k in vary:
            E[k]+=ids%(widths[k]+1)
            ids//=widths[k]+1
        E[pivot]=0
        E[pivot]=S-E.sum(axis=0)
        E=E[:,(E[pivot]>=lo[pivot])&(E[pivot]<=hi[pivot])&(E[:-1]>=E[1:]).all(axis=0)]
        ok=channel(E,u,v,p,q)&channel(L-E[::-1],w,z,s,t)
        count+=int(ok.sum())
        if listing:
            ans.extend(map(tuple,E[:,ok].T.tolist()))
    return ans if listing else count

# Integral normals for both label polytopes. At any relative-interior
# integral label, a row that varies on the fiber has slack at least 1.
def normals(P,Q):
    zero=np.zeros(6,dtype=int)
    rows=set()
    def add(x):
        rows.add(tuple(x.tolist()))
    for T,(p,q) in [(list(np.eye(6,dtype=int)),P),
                      (list(-np.eye(6,dtype=int)[::-1]),Q)]:
        T=T+[zero]
        for j in range(6):
            add(T[j]); add(T[j]-T[j+1])
            if j>=2:
                add(-T[j])
        for i in (0,p,p+q):
            js=[j for j in range(6) if j not in (i,i-1)]
            for choices in product((False,True),repeat=len(js)):
                add(-T[i]-sum((T[j+1] for j,c in zip(js,choices) if c),zero))
    return np.array(sorted(rows),dtype=int)

moves=np.array([x for x in product(range(-2,3),repeat=6) if sum(x)==0 and any(x)])
types=[(p,h-p) for h in (3,4,5) for p in range(1,h)]
summary,idx,examples=Counter(),Counter(),{}
unresolved=[]
for P,Q in combinations_with_replacement(types,2):
    R,sims=cones(P,Q)
    assert all(labels(r,P,Q,1)>0 for r in R)
    ys,ix=representatives(R,sims)
    idx.update(ix)
    A=normals(P,Q)
    safe=moves[(A@moves.T>=-1).all(axis=0)]
    for y in sorted(ys):
        B=labels(y,P,Q,1,True)
        n=len(B)
        assert n>0
        if n>=4:
            summary["at least four; all extensions excluded"]+=1
            continue
        if n<=2:
            summary[f"{n} base; same-face dimension {n-1}"]+=1
            continue
        H=(1,3)+tuple(labels(y,P,Q,m) for m in range(2,6))
        if H==(1,3,5,7,9,11):
            summary["three; same-face dimension one"]+=1
        elif H==(1,3,6,10,15,21):
            x=np.array(B[1])-B[0]
            z=np.array(B[2])-B[0]
            pair=next(((i,j) for i,j in combinations(range(6),2) if x[i]*z[j]!=x[j]*z[i]),None)
            if pair is None:
                unresolved.append((P,Q,y,B,"collinear triangle"))
                continue
            i,j=pair
            D=x[i]*z[j]-x[j]*z[i]
            fit=(D*safe==(safe[:,i]*z[j]-safe[:,j]*z[i])[:,None]*x+
                 (x[i]*safe[:,j]-x[j]*safe[:,i])[:,None]*z).all(axis=1)
            cnt=int(fit.sum())
            if cnt>=3:
                summary["three; same-face dimension two, no interior at base three"]+=1
                examples.setdefault("interior moves",(P,Q,y,B,safe[fit][:3].tolist()))
            else:
                summary["three; dimension two, interior test unresolved"]+=1
                unresolved.append((P,Q,y,B,cnt))
        else:
            print("Exceptional fundamental representative",P,Q,y,B,H,flush=True)
            for m in range(2,9):
                c=labels(y,P,Q,m)
                if c not in (2*m+1,(m+1)*(m+2)//2):
                    print("Counterexample scale, count, labels:",m,c,labels(y,P,Q,m,True))
                    break
            raise SystemExit
print("Simplices by saturated index:",dict(idx))
print("Positive fundamental representatives, deduplicated per type:",dict(summary))
print("Unresolved representatives:",len(unresolved),"first eight:",unresolved[:8])
print("Move certificate example:",examples)
```
