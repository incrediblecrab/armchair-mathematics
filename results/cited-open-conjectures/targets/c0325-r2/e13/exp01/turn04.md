```python
from math import comb
from functools import lru_cache
from collections import Counter
from itertools import combinations, product
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def parts(n,k):
    if not n: yield ()
    for i in range(min(n,k),0,-1):
        for p in parts(n-i,i): yield (i,)+p

@lru_cache(None)
def fs(n,k):
    if k<=2: return ((2,)*n,) if k==2 or not n else ()
    w=C(k,2)
    return tuple((k,)*u+p for u in range(n//w+1) for p in fs(n-u*w,k-1))

def halves(n,m):
    for d in parts(n,min(n-1,m-2)):
        for f in fs(C(n,2)-sum(C(k,2) for k in d),min(len(d),n-1,m-1)):
            if len(f)<m or sum(f)>n*(m-2): continue
            ks=sorted((k for k in d+f if k>2),reverse=True)
            if all(sum(ks[:i])-C(i,2)<=n for i in range(2,len(ks)+1)):
                yield d,f

def profilepairs(a,b):
    qs=[(r,s,h) for r in range(a+1) for s in range(b+1) for h in (0,1)
        if r+s+h>=2]
    tot=np.array([3*C(a,r)*C(b,s) for r,s,h in qs])
    @lru_cache(None)
    def w(i,j,e):
        return np.array([sum(C(i,u)*C(a-i,r-u)*C(j,v)*C(b-j,s-v)*
                         (3-k+(r+s+h)*(k==r+s+h))
                         for u in range(max(0,r-a+i),min(i,r)+1)
                         for v in range(max(0,s-b+j),min(j,s)+1)
                         if (k:=u+v+h*e)>=2) for r,s,h in qs])
    z=w(1,1,0)
    def tab(n,m,red):
        P=[]; A=[]
        for d,f in halves(n,m):
            def W(k,l,h): return w(k,l,h) if red else w(l,k,h)
            row=sum(v*W(k,0,1) for k,v in Counter(d).items())+sum(
                v*(W(k,1,0)-k*z) for k,v in Counter(f).items())
            P.append((d,f)); A.append(row)
        return P,np.array(A)
    R,A=tab(a,b,1); B,D=tab(b,a,0)
    used=np.array([sum(f) for d,f in B])
    return [(r,B[j]) for r,row in zip(R,A) for j in np.flatnonzero(
        (used+sum(r[1])<=a*b)&np.all(D>=tot-a*b*z-row,axis=1))]

@lru_cache(None)
def skeletons(p,m):
    d,f=p; n=sum(d); ks=tuple(k for k in f if k>2)
    states={tuple(sorted((0,)*k for k in d))}
    @lru_cache(None)
    def saved(x):
        return sum(k-2 for i,k in enumerate(ks) if x>>i&1)
    for t,k in enumerate(ks):
        after=set()
        rem=sum(l-2 for l in ks[t+1:])
        for gs in states:
            for ix in combinations(range(len(gs)),k):
                if any(i and gs[i-1]==gs[i] and i-1 not in ix for i in ix): continue
                new=list(gs)
                def choose(j,used):
                    if j==k:
                        if all(n-len(g)-saved(x)-rem<=m-2 for g in new for x in g):
                            after.add(tuple(sorted(new)))
                        return
                    i=ix[j]
                    for x in set(gs[i]):
                        if x&used: continue
                        g=list(gs[i]); g[g.index(x)]|=1<<t; new[i]=tuple(sorted(g))
                        choose(j+1,used|x)
                    new[i]=gs[i]
                choose(0,0)
        states=after
        if not states: break
    ans=set()
    for gs in states:
        dirs=[]; edges=[0]*len(ks); i=0
        for g in gs:
            dirs.append(((1<<len(g))-1)<<i)
            for x in g:
                for t in range(len(ks)):
                    if x>>t&1: edges[t]|=1<<i
                i+=1
        for i,j in combinations(range(n),2):
            u=(1<<i)|(1<<j)
            if not any((v&u)==u for v in dirs+edges): edges.append(u)
        cap=tuple(m-sum(v>>i&1 for v in edges) for i in range(n))
        if min(cap)>=2: ans.add((tuple(dirs),tuple(sorted(edges)),cap))
    return sorted(ans)

@lru_cache(None)
def arrays(n,m):
    M=np.arange(1<<n)
    pop=np.array([int(x).bit_count() for x in M])
    # W[i,j,e,s] counts a vertex incident with i opposite lines, j
    # retained named lines, and possibly h. Only opposite lines are averaged.
    W=np.zeros((m+1,n+1,2,n+1,2*(m+1)),dtype=np.int32)
    T=np.zeros((n+1,2*(m+1)),dtype=np.int32)
    for s,r,h in product(range(n+1),range(m+1),range(2)):
        N=s+r+h
        if N<2: continue
        t=2*r+h; T[s,t]=3*C(m,r)
        for i,j,e in product(range(m+1),range(s+1),range(2)):
            W[i,j,e,s,t]=sum(C(i,u)*C(m-i,r-u)*(3-k+N*(N==k))
                             for u in range(i+1) if (k:=u+j+e*h)>=2)
    return M,pop,W,T

@lru_cache(None)
def refinement(p,q):
    # Fix every subset S of the named color p; sum Melchior over each
    # opposite subset size. A crossing of q is assigned to its witness
    # in p, but the labels of its incident q-lines are not needed.
    d,f=p; D,F=q; n=sum(d); m=sum(D)
    sk=skeletons(p,m)
    if not sk: return False
    M,pop,W,T=arrays(n,m)
    ks=tuple(sorted(set(F))); mx=tuple(F.count(k) for k in ks)
    codes=list(product(*(range(v+1) for v in mx)))
    idx={v:i for i,v in enumerate(codes)}
    counts=np.array(codes,dtype=np.int32)
    costs=counts@np.array(ks)
    last=len(codes)-1
    contained=[[j for j,c in enumerate(codes) if j and all(x<=y for x,y in zip(c,v))]
               for v in codes]
    # Code arithmetic is mixed radix: addition/subtraction agrees with
    # multiset addition/subtraction whenever there is no carry/borrow.
    delta=np.array([W[k,1,0]-W[k,0,0]-k*W[1,1,0] for k in ks])
    adjust=(counts@delta.reshape(len(ks),-1)).reshape(len(codes),n+1,-1)
    base=sum(W[k,0,1] for k in D)+sum(W[k,0,0] for k in F)-T
    for dirs,edges,cap in sk:
        opt=[[j for j in contained[v] if costs[j]<=c] for c in set(cap)
             for v in ()]  # populated lazily below
        if max(ks)>max(cap) or sum(F)>sum(cap): continue
        ordinary=np.array([sum(c for i,c in enumerate(cap) if int(S)>>i&1) for S in M])
        slack=base[pop]+ordinary[:,None]*W[1,1,0,pop]
        for mask in dirs: slack+=W[0,pop[M&mask],1,pop]
        for mask in edges: slack+=W[1,pop[M&mask],0,pop]
        ok=np.empty((1<<n,len(codes)),dtype=bool)
        for s in range(n+1):
            ix=np.flatnonzero(pop==s)
            ok[ix]=np.all(slack[ix,None,:]+adjust[None,:,s,:]>=0,axis=2)
        ok &= ok[::-1,::-1].copy()
        if not ok[0,0]: continue
        choices=[[j for j in contained[last] if costs[j]<=cap[i] and ok[1<<i,j]]
                 for i in range(n)]
        if any(not opts for opts in choices): continue
        order=sorted(range(n),key=lambda i:len(choices[i]))
        admits=[set(row) for row in contained]
        def dfs(t,remaining,sub,assign):
            if t==n: return remaining==0
            i=order[t]
            for j in choices[i]:
                if j not in admits[remaining]: continue
                rem=remaining-j
                if sum(codes[rem])<n-t-1: continue
                more=sub+(1<<i); vals=assign+j
                if np.all(ok[more,vals]) and dfs(t+1,rem,np.r_[sub,more],np.r_[assign,vals]):
                    return True
            return False
        if dfs(0,last,np.array([0]),np.array([0])): return True
    return False

def short(p):
    d,f=p
    return ''.join(map(str,d))+'/'+''.join(str(k) for k in f if k>2)

for b in (7,8,9):
    ps=profilepairs(7,b)
    one=[(r,s) for r,s in ps if refinement(r,s)]
    both=[(r,s) for r,s in one if refinement(s,r)]
    print("b",b,"global",len(ps),"fixed red subsets",len(one),
          "both named-color tests",len(both),flush=True)
    for r in sorted({r for r,s in both}):
        print(short(r),":"," ".join(sorted(short(s) for u,s in both if r==u)),flush=True)
```
