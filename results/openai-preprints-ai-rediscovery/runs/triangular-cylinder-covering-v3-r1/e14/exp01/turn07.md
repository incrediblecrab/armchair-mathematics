```python
import itertools as it, math, time
from functools import lru_cache
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Use a tetrahedral mesh invariant under ALL 24 vertex permutations.
# Each octahedral hole is split from its center to its eight triangular faces.
# This aligns every sharp matching cut on even meshes. Turn 6's two
# exceptional frames are one S4 orbit: the correct edge step ratio is 1:2:1.
E=np.eye(4,dtype=int)
per=list(it.permutations(range(4)))
def tup(x): return tuple(map(int,x))
K=[];shape=[]
for n in (1,2,3):
    V=[tuple(2*int(i in S) for i in range(4)) for S in it.combinations(range(4),n)]
    if n==2:
        for i in range(4):
            for side in (0,2):
                K.append((n,i,side))
                shape.append(sorted([(1,1,1,1)]+[v for v in V if v[i]==side]))
    else:
        K.append((n,-1,-1));shape.append(sorted(V))
shape_index={tuple(v):i for i,v in enumerate(shape)}
types=np.array([[shape_index[tuple(sorted(tuple(v[i] for i in p) for v in V))]
                 for V in shape] for p in per])
def cp(a,b):return tuple(map(int,np.cross(a,b)))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def normvec(n):
    g=math.gcd(*n)
    if not g:return None
    if next(x for x in n if x)<0:g=-g
    return tuple(x//g for x in n)
W=[];det=[]
for V4 in shape:
    V=np.array(V4)[:,1:]
    face=[]
    for i in range(4):
        a,b,c=np.delete(V,i,axis=0)
        n=normvec(cp(b-a,c-a));h=dot(n,a)
        if dot(n,V[i])>h:n=tuple(-x for x in n);h=-h
        face.append((n,int(h)))
    W.append(face);det.append(abs(round(np.linalg.det(V[1:]-V[0]))))
assert set(det)=={4,8}

@lru_cache(None)
def stencil(d4):
    d=d4[1:];k=next(i for i in range(3) if d[i]);u,v=[i for i in range(3) if i!=k]
    def offset(t):return (Q(t[u])-Q(t[k]*d[u],d[k]),Q(t[v])-Q(t[k]*d[v],d[k]))
    # Relative integer levels for translates by 2Z^3.
    lines={}
    for V4 in shape:
        V=[a[1:] for a in V4]
        for a,b in it.combinations(V,2):
            n=normvec(cp(d,tuple(x-y for x,y in zip(a,b))))
            if n:lines.setdefault(n,set()).add(dot(n,a)%2)
    rays=set()
    for face in W:
        for n,b in face:
            if not dot(n,d):
                x,y=n[v],-n[u];g=math.gcd(x,y)
                rays.update([(x//g,y//g),(-x//g,-y//g)])
    rays=sorted(rays,key=lambda h:math.atan2(h[1],h[0]))
    tests=[(a+c,b+e) if (a+c,b+e)!=(0,0) else (-b,a)
           for (a,b),(c,e) in zip(rays,rays[1:]+rays[:1])] or [(0,0)]
    raw=[]
    for V4,face in zip(shape,W):
        V=[a[1:] for a in V4]
        lev={n:[i for i in range(min(dot(n,a) for a in V),max(dot(n,a) for a in V)+1)
                if i%2 in rs] for n,rs in lines.items()}
        pts=set()
        for n,m in it.combinations(lev,2):
            D=n[u]*m[v]-n[v]*m[u]
            if D:
                for a,b in it.product(lev[n],lev[m]):
                    pts.add((Q(a*m[v]-b*n[v],D),Q(b*n[u]-a*m[u],D)))
        out=[]
        for X,Y in sorted(pts):
            lo=[];hi=[];side=[]
            for n,b in face:
                f=b-n[u]*X-n[v]*Y;s=dot(n,d)
                if s>0:hi.append(f/s)
                elif s<0:lo.append(f/s)
                elif f<0:break
                elif f==0:side.append(n)
            else:
                h=min(hi)-max(lo)
                if h>0:
                    for l,(a,b) in enumerate(tests):
                        if all(n[u]*a+n[v]*b<=0 for n in side):out.append((X,Y,l,h))
        raw.append(out)
    sc=math.lcm(abs(d[k]),*(t.denominator for s in raw for r in s for t in r[:2]))
    M=math.lcm(*(r[3].denominator for s in raw for r in s))
    packed=[[(int(X*sc),int(Y*sc),l,int(w*M)) for X,Y,l,w in s] for s in raw]
    def key(b):
        t=b[1:]
        return (2*(t[u]*d[k]-t[k]*d[u])*(sc//d[k]),
                2*(t[v]*d[k]-t[k]*d[v])*(sc//d[k]))
    return packed,key,M

F=np.array([(0,0,0),(1,0,0),(1,1,0),(2,1,0),(2,1,1),(0,1,1),(0,0,1)])
T=F@np.array([E[1]-E[0],-2*(E[2]-E[0]),E[1]-E[3]])
def comps(s):
    return [(i,j,k,s-i-j-k) for i in range(s+1) for j in range(s+1-i)
            for k in range(s+1-i-j)]
def geom(N):
    cell=[(b,j) for j,(n,_,_) in enumerate(K) for b in comps(N-n)]
    ix={c:i for i,c in enumerate(cell)};nc=len(cell)
    perm=np.array([[ix[tuple(b[i] for i in p),types[h,j]] for b,j in cell]
                   for h,p in enumerate(per)],dtype=np.int32)
    reps=np.unique(perm.min(axis=0))
    assert np.array_equal(perm[:,reps].min(axis=0),reps)
    groups=[]
    # Enumerate placements that charge 4 in each sharp cover a.e., using
    # cell interiors. No matching cut crosses the interior of a mesh cell.
    mid=np.array([np.array(b)*2+np.array(shape[j]).mean(axis=0) for b,j in cell])
    sides=np.array([mid[:,0]+mid[:,i]>N for i in (1,2,3)])
    assert all(np.all(mid[:,0]+mid[:,i]!=N) for i in (1,2,3))
    for k in range(1,N+1):
        need=-k*T.min(axis=0)
        if need.sum()>N-1:break
        for j,(n,_,_) in enumerate(K):
            for q in comps(N-n-int(need.sum())):
                cells=np.array([ix[tup(q+need+k*a),j] for a in T])
                if all(set(np.flatnonzero(sides[h,cells]))==target for h,target in enumerate(
                        [set(range(7)),{0,1,2,5,6},{2,5}])):
                    groups.append(cells)
    return cell,perm,reps,groups

def build(N,cell,ds):
    nc=len(cell);P=np.empty((nc,len(ds)),dtype=np.int32);npr=0
    rr=[];cc=[];vv=[];rd=[];M=[];ns=[]
    for d,vec in enumerate(ds):
        S,key,m=stencil(vec)
        keys=[(*key(b),j) for b,j in cell]
        lookup={k:npr+l for l,k in enumerate(sorted(set(keys)))}
        P[:,d]=[lookup[k] for k in keys];npr+=len(lookup)
        rows={}
        for (x,y,j),col in lookup.items():
            for X,Y,l,w in S[j]:
                k=x+X,y+Y,l
                if k not in rows:
                    rows[k]=len(rd);rd.append(d);M.append(m);ns.append(dot(vec,vec)//2)
                rr.append(rows[k]);cc.append(col);vv.append(w)
    D=sparse.csc_matrix((vv,(rr,cc)),shape=(len(rd),npr),dtype=np.int64)
    return P,D,np.array(M,dtype=np.int64),np.array(ns,dtype=np.int64)

def inc(n,cols):
    ptr=np.r_[0,np.cumsum([len(x) for x in cols])]
    return sparse.csc_matrix((np.ones(int(ptr[-1]),dtype=np.int64),
                              np.concatenate(cols),ptr),shape=(n,len(cols)))

def run(N,ds,G):
    cell,perm,reps,groups=G
    P,D,M,ns=build(N,cell,ds)
    A0=D@inc(D.shape[1],[P[perm[:,i]].ravel() for i in reps])
    r0=np.array([24*det[cell[i][1]] for i in reps])
    # Each orbit column SUMS over 24 equally weighted placements. For
    # motifs, dedup within each (placement, direction), never across them.
    extras=[];re=[]
    for js in groups:
        pp=P[perm[:,js]]
        extras.append(np.concatenate([np.unique(A[:,d]) for A in pp for d in range(len(ds))]))
        re.append(24*4*det[cell[js[0]][1]])
    rhs=M/np.sqrt(ns)
    def opt(A,r):
        f=linprog(-r,A_ub=A,b_ub=rhs,bounds=(0,None),method="highs",
                  options={"time_limit":20})
        return f if f.success else None
    f=opt(A0,r0)
    if f is None:print("  singleton timeout",flush=True);return
    den=10**8
    yi=np.rint(np.maximum(0,-f.ineqlin.marginals)*den).astype(np.int64)
    A0y=A0.T@yi
    scale=min(Q(int(x),int(y)) for x,y in zip(A0y,r0))
    cap=[math.isqrt(int(m)**2*den**2//int(n)) for m,n in zip(M,ns)]
    upper=Q(sum(int(a)*(b+1) for a,b in zip(yi,cap)),den)/scale
    print("  rows, singleton/full target:",len(M),-f.fun,6*N*N,flush=True)
    if not groups or -f.fun>=6*N*N-1e-8:return
    B=D@inc(D.shape[1],extras);re=np.array(re)
    prices=-(B.T@f.ineqlin.marginals)/re
    print("  minimum tight motif price/reward",min(prices),flush=True)
    if min(prices)>1-1e-9:return
    A=sparse.hstack([A0,B],format="csc");r=np.r_[r0,re]
    f=opt(A,r)
    if f is None:print("  mixture timeout",flush=True);return
    w=np.floor(np.maximum(0,f.x)*den).astype(np.int64)
    load=A@w
    shrink=min([Q(1)]+[Q(b,int(a)) for a,b in zip(load,cap) if a>b])
    w=np.array([int(shrink*int(a)) for a in w],dtype=np.int64)
    assert all(int(a)<=b for a,b in zip(A@w,cap))
    lb=Q(int(w@r),den)
    print("  mixture, exact lb, singleton ub, strict separation:",-f.fun,lb,upper,lb>upper,
          "positive motif orbits:",np.count_nonzero(w[len(reps):]),flush=True)
    return lb>upper

start=time.monotonic()
edge=(-1,1,0,0)
for N in (6,8,10,12,16,20):
    G=geom(N)
    print("N, cells, singleton orbits, matching-tight motif orbit seeds:",
          N,len(G[0]),len(G[2]),len(G[3]),flush=True)
    for tilt in [(-2,1,1,0),(-2,2,-1,1),(-3,2,1,0),(-3,3,1,-1),(-5,3,1,1)]:
        print(" tilt orbit",tilt,flush=True)
        if run(N,[edge,tilt],G):break
        if time.monotonic()-start>235:break
    else:continue
    break
```
