```python
from math import comb
from functools import lru_cache
from itertools import product, combinations
from collections import Counter
import numpy as np

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def parts(n,h):
    if n==0:return ((),)
    return tuple((k,)+q for k in range(min(n,h),0,-1) for q in parts(n-k,k))

@lru_cache(None)
def sec(n,h):
    if n==0:return ((),)
    return tuple((k,)+q for k in range(2,h+1) if C(k,2)<=n for q in sec(n-C(k,2),k))

@lru_cache(None)
def mininc(d,o):
    dp=[0]+[1000]*d
    for k in o:
        for j in range(d,k-2,-1):dp[j]=min(dp[j],dp[j-k+1]+1)
    return dp[d]

def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2):continue
            if any(mininc(n-h,o)>m-2 for h in p):continue
            out.append((p,o))
    return out

def score(N,h,H):
    if h<2:return 0
    f={2:4,3:3,4:0}.get(h,4*(4-h)) if H else 3-h
    if 2*h<=N+1:return f
    d=N-h;rhs=4*N if H else 3
    lo=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
    return f-(lo-rhs if d<=(2 if H else 0) or lo>rhs else 0)

def inputs(a,b):
    P,Q=profiles(a,b),profiles(b,a)
    ty=[(0,1,1)]
    for n,z in ((a,0),(b,1)):
        for k in range(1,n+1):
            ty.append((1,0,k) if z else (1,k,0))
            if k>1:ty.append((0,1,k) if z else (0,k,1))
    idx={v:i for i,v in enumerate(ty)}
    def hist(G,z):
        A=np.zeros((len(G),len(ty)),np.int64)
        for i,(p,o) in enumerate(G):
            for k in p:A[i,idx[(1,0,k) if z else (1,k,0)]]+=1
            for k in o:A[i,idx[(0,1,k) if z else (0,k,1)]]+=1
            A[i,0]=-sum(o)
        return A
    A,B=hist(P,0),hist(Q,1)
    cols=[]; bound=[]
    for s,i,j,H in product(range(2),range(a+1),range(b+1),range(2)):
        N=s+i+j
        if N<(6 if H else 3):continue
        sc=[score(N,h,H) for h in range(N+1)]
        cols.append([sum(C(r,x)*C(a-r,i-x)*C(u,y)*C(b-u,j-y)*sc[e*s+x+y]
                    for x in range(min(i,r)+1) for y in range(min(j,u)+1)) for e,r,u in ty])
        bound.append(C(a,i)*C(b,j)*(4*N if H else 3))
    M=np.array(cols,dtype=np.int64).T
    X,Y,K=A@M,B@M,a*b*M[0]-bound
    ii=np.arange(len(P));jj=np.arange(len(Q))
    while len(ii) and len(jj):
        old=(len(ii),len(jj))
        ii=ii[np.all(X[ii]+Y[jj].max(axis=0)+K>=0,axis=1)]
        if len(ii):jj=jj[np.all(Y[jj]+X[ii].max(axis=0)+K>=0,axis=1)]
        if old==(len(ii),len(jj)):break
    if not len(ii) or not len(jj):return P,Q,[],np.array(ty),np.empty((0,len(ty)),np.int64)
    active=np.flatnonzero(X[ii].min(axis=0)+Y[jj].min(axis=0)+K<0)
    sel=np.sum(X[ii[::max(1,len(ii)//32)],None,:]+Y[None,jj[::max(1,len(jj)//32)],:]+K<0,axis=(0,1))
    active=active[np.argsort(-sel[active],kind="stable")]
    oe=np.array([sum(o) for _,o in Q]);pm=np.array([p[0] for p,_ in Q])
    ans=[]
    for i in ii:
        js=jj[oe[jj]+sum(P[i][1])<=a*b]
        if P[i][0][0]==1:js=js[pm[js]>1]
        for k in range(0,len(active),12):
            if not len(js):break
            ix=active[k:k+12]
            js=js[np.all(Y[np.ix_(js,ix)]>=-K[ix]-X[i,ix],axis=1)]
        ans.extend((int(i),int(j)) for j in js)
    S=np.array(ans)
    H=A[S[:,0]]+B[S[:,1]];H[:,0]+=a*b
    assert (H>=0).all()
    return P,Q,ans,np.array(ty),H

def witnesses(a,b,Z,H):
    rays={8:((4,0,3),(20,0,9),(2,1,0)),
          9:((4,0,3),(11,0,7),(10,7,0),(7,0,9),(0,127,138),(2,1,0))}[a]
    fail=np.zeros(len(H),bool)
    for v in rays:
        d=v[0]+a*v[1]+b*v[2];s=Z@v;m=np.max(np.where(Z!=0,v,0),axis=1)
        fail|=(H@(3*s>2*d).astype(np.int64)==0)&(9*(H@(s*s-np.maximum(0,2*m-s)**2))<12*d*d)
    return fail

# Test redundancy with elementary one-color pair bounds, independently of
# the earlier SAT representation. For an arbitrary union W of pencil groups,
# every off-pencil k-secant needs >=k-(# groups outside W) distinct
# points in W. Pairs in W cannot be consumed twice. For fixed |W| in
# GROUPS the smallest point groups minimize the available pair count.
@lru_cache(None)
def simple(p,o,m):
    n=sum(p);g=len(p);d=m-2
    for s in range(1,g+1):
        W=p[-s:]
        demand=sum(C(max(0,k-(g-s)),2) for k in o)
        avail=sum(h*j for h,j in combinations(W,2))
        if demand>avail:return ("group pairs",s,demand,avail)
    # Anchor a largest off-pencil secant. Its group signature is determined
    # by its selected pencil group sizes, including multiplicity. For the
    # other secants, at most one point can lie on the anchor, and at most
    # one point can lie in any pencil group. Work on the actual small
    # ground set to get lower/upper bounds on exterior and interior pairs.
    k=max(o); other=list(o);other.remove(k)
    group=tuple(g for g,h in enumerate(p) for _ in range(h))
    reps={}
    for gs in combinations(range(len(p)),k):
        reps.setdefault(tuple(sorted(p[j] for j in gs)),gs)
    if not reps:return ("no anchor",)
    why=Counter()
    for gs in reps.values():
        G=set(gs)
        if any((h-int(t in G))>0 and k-int(t in G)>d for t,h in enumerate(p)):
            why["exterior point degree"]+=1;continue
        anchor={group.index(j) for j in gs}
        outside=sorted(set(range(n))-anchor)
        ti={j:sum(group[x]==j for x in outside) for j in set(group)}
        if any(v>len([j for j in ti if ti[j]])+1 for v in other):
            why["secant size"]+=1;continue
        cap=sum(group[i]!=group[j] for i,j in combinations(outside,2))
        demand=sum(C(z-1,2) for z in other)
        if demand>cap:
            why["exterior pairs"]+=1;continue
        # The anchor splits the points in two. Count all pairs between
        # inside and outside, and within outside, broken down by subsets
        # W of pencil groups. Each candidate secant contributes an integer
        # in [min,max] for each statistic. No joint attainability presumed.
        forms=[]
        for W0 in parts(0,0):pass
        # Enumerate subsets up to permutations preserving pencil size and
        # membership of the anchor point. Such permutations preserve all counts.
        seen=set()
        for mask in range(1,1<<len(p)):
            selected={i for i in range(len(p)) if mask>>i&1}
            sig=tuple(sorted((p[i],i in G) for i in selected))
            if sig in seen:continue
            seen.add(sig)
            O={i for i in outside if group[i] in selected}
            I={i for i in anchor if group[i] in selected}
            forms.append((O,I))
        pairs=lambda a,b:sum(group[i]!=group[j] for i in a for j in b)
        features=[]
        for O,I in forms:
            O2=set(outside)-O;I2=anchor-I
            features.extend((set(combinations(sorted(O),2)),
                             {tuple(sorted((i,j))) for i in O for j in O2},
                             {tuple(sorted((i,j))) for i in O for j in I},
                             {tuple(sorted((i,j))) for i in O for j in I2}))
        actual={pair for pair in combinations(range(n),2)
                if group[pair[0]]!=group[pair[1]] and not set(pair)<=anchor}
        features=list(set(frozenset(F&actual) for F in features)-{frozenset()})
        pairs0=sorted(actual);seq={pair:i for i,pair in enumerate(pairs0)}
        bit=lambda PP:sum(1<<seq[t] for t in PP)
        features=[bit(t) for t in features]
        low=[0]*len(features);high=low.copy();ok=True
        for z,ct in Counter(other).items():
            candidates=[bit(combinations(L,2)) for L in combinations(range(n),z)
                    if len({group[j] for j in L})==z and len(anchor.intersection(L))<=1]
            if len(candidates)<ct:ok=False;break
            for f,F in enumerate(features):
                # If only a few candidates achieve an extreme, using the
                # ct smallest/largest distinct candidates is a stronger bound.
                values=sorted((mask&F).bit_count() for mask in candidates)
                low[f]+=sum(values[:ct]);high[f]+=sum(values[-ct:])
        if not ok or any(not l<=F.bit_count()<=h for F,l,h in zip(features,low,high)):
            why["anchored pair projections"]+=1;continue
        return None
    return ("all anchor signatures impossible",tuple(sorted(why.items())))

for a,b in ((8,11),(9,10)):
    P,Q,S,Z,H=inputs(a,b)
    bad=witnesses(a,b,Z,H)
    unresolved=[];covered=Counter();examples={}
    for f,row in zip(bad,S):
        if not f:continue
        i,j=row
        u,w=simple(*P[i],b),simple(*Q[j],a)
        if not u and not w:unresolved.append(row);continue
        color,t=("red",u) if u else ("blue",w)
        why=(color,t[0]);covered[why]+=1
        examples.setdefault(why,(row,t))
    print("BMY-strict",a,b,int(bad.sum()),"proved redundant with elementary pair bounds",
          dict(covered),"examples",examples,"remaining",len(unresolved),flush=True)
    if unresolved:
        print("first residual profiles",
              [(r,P[r[0]],Q[r[1]]) for r in unresolved[:3]],flush=True)
```
