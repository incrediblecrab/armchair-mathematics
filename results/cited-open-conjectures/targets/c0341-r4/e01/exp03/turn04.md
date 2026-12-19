```python
from fractions import Fraction as F
from collections import Counter
from math import inf, lcm
from heapq import heappop, heappush
from time import monotonic
import random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Unrestricted lengths. Plant a short even separating ring; shorten the
# other paths only when every odd closed walk still has length >= h.
def core(H, seed, hubs):
    R=random.Random(seed)
    ring=lambda i:[4*i+j for j in range(4)]
    B=[ring(i)+ring(i+1) for i in range(H)]
    E=[]
    for i in range(H+1):
        for j in range(4): E.append((4*i+j,4*i+(j+1)%4))
    for i in range(H):
        for j in range(4): E.append((4*i+j,4*i+4+j))
    mask=0
    for i in range(H):
        for j in range(4):
            t=(j+1)%4; r=R.randrange(2); mask|=r<<(4*i+j)
            E.append((4*i+t,4*i+4+j) if r else (4*i+j,4*i+4+t))
    caps=[]
    for i in (0,H):
        r=R.randrange(2); caps.append(r)
        if hubs & (1<<(i==H)):
            v=4*(H+1)+int(i==H); bag=ring(i)+[v]
            if i==0: B.insert(0,bag)
            else: B.append(bag)
            E.extend((u,v) for u in ring(i))
        else: E.append((4*i+r,4*i+r+2))
    return B,E,mask,caps

def adjacency(E):
    A=[[] for _ in range(1+max(max(e) for e in E))]
    for j,(u,v) in enumerate(E):
        A[u].append((v,j)); A[v].append((u,j))
    return A

def distance(A,L,s,t,parity,skip=-1,cut=inf):
    # parity=None: ordinary distance; otherwise distance in the parity lift.
    Q=[(0,s,0)]; seen=set()
    while Q:
        z,u,r=heappop(Q)
        if z>=cut: break
        if (u,r) in seen: continue
        seen.add((u,r))
        if u==t and (parity is None or r==parity): return z
        for v,j in A[u]:
            if j==skip: continue
            w=L[j]; rr=(r+w)%2 if parity is not None else 0
            if (v,rr) not in seen and z+w<cut: heappush(Q,(z+w,v,rr))
    return inf

def lengths(H,E,A,h,seed):
    R=random.Random(seed)
    oddprob=(.35,.55,.75,.9,1.)[seed%5]
    parity=[int(R.random()<oddprob) for e in E]
    L=[h+((h-b)%2) for b in parity]
    seam=4*(H//2); planted=([1,1,1,1],[1,1,2,2],[1,2,1,2])[seed%3]
    L[seam:seam+4]=planted
    order=[j for j in range(len(E)) if not seam<=j<seam+4]
    # Two schedules: concentrate the shortening, or spread it over passes.
    balanced=seed%4!=0
    active=order[:]
    while active:
        R.shuffle(active); nxt=[]
        for j in active:
            u,v=E[j]; w=L[j]; base=1 if w%2 else 2
            detour=distance(A,L,u,v,1-w%2,j,h-base)
            floor=base if detour==inf else max(base,h-detour)
            assert floor%2==w%2 and floor<=w
            L[j]=max(floor,w-2) if balanced else floor
            if L[j]>floor: nxt.append(j)
        active=nxt
    return L

def lp(B,E,L):
    ns=[1<<len(b) for b in B]; starts=np.cumsum([0]+ns[:-1]); p=sum(ns)
    eq=([],[],[],[]); ub=([],[],[],[])
    def row(D,terms,rhs):
        I,J,V,b=D; i=len(b); b.append(rhs)
        for cols,v in terms:
            if v:
                cols=list(cols); I.extend([i]*len(cols)); J.extend(cols); V.extend([v]*len(cols))
    pats=[np.arange(n) for n in ns]
    masks=[{v:(pats[i]&(1<<k))!=0 for k,v in enumerate(bag)} for i,bag in enumerate(B)]
    def cols(i,mask): return starts[i]+pats[i][mask]
    row(eq,[(pats[0],1)],1)
    seen=set()
    for i,bag in enumerate(B):
        for v in bag:
            if v not in seen:
                row(eq,[(cols(i,masks[i][v]),1),([p],-1)],0); seen.add(v)
        if i:
            seam=sorted(set(bag)&set(B[i-1]))
            def groups(t):
                codes=sum((masks[t][v].astype(int)<<s for s,v in enumerate(seam)),np.zeros(ns[t],int))
                return [cols(t,codes==s) for s in range(1<<len(seam))]
            for x,y in zip(groups(i-1),groups(i)): row(eq,[(x,1),(y,-1)],0)
    for (u,v),w in zip(E,L):
        i=next(i for i,M in enumerate(masks) if u in M and v in M)
        z=cols(i,masks[i][u]&masks[i][v]); s=w//2
        row(ub,[(z,1 if w%2 else -1),([p],2*s+(w%2==0))],s)
    row(ub,[([p],2)],1)
    def mat(D):
        I,J,V,b=D
        return coo_matrix((V,(I,J)),shape=(len(b),p+1),dtype=np.int64).tocsr(),np.array(b,dtype=np.int64)
    A,b=mat(eq); U,g=mat(ub); c=np.zeros(p+1,dtype=np.int64); c[p]=-1
    res=linprog(c,A_eq=A,b_eq=b,A_ub=U,b_ub=g,bounds=(0,None),method="highs-ds")
    if not res.success: return None
    def integers(vec,lim):
        x=[F(float(z)).limit_denominator(lim) if z else F(0) for z in vec]
        D=lcm(*(v.denominator for v in x))
        return [v.numerator*(D//v.denominator) for v in x],D
    def product(M,x):
        T=M.tocoo(); out=[0]*M.shape[0]
        for i,j,z in zip(T.row.tolist(),T.col.tolist(),T.data.tolist()):
            if x[j]: out[i]+=z*x[j]
        return out
    for lim in (10000,1000000):
        x,D=integers(res.x,lim)
        if min(x)<0 or product(A,x)!=[int(v)*D for v in b] or any(z>int(v)*D for z,v in zip(product(U,x),g)): continue
        y,D2=integers(np.r_[res.eqlin.marginals,res.ineqlin.marginals],lim)
        s,t=y[:len(b)],y[len(b):]
        if max(t)>0 or any(z+w>int(v)*D2 for z,w,v in zip(product(A.T,s),product(U.T,t),c)): continue
        val=F(sum(z*int(v) for z,v in zip(s,b))+sum(z*int(v) for z,v in zip(t,g)),D2)
        if val==F(-x[-1],D): return -1/val
    return None

start=monotonic(); hist=Counter(); bad=Counter(); best={}; retained=[]
for n in range(640):
    h=(7,9,11,13)[n%4]; H=(2,3,4,5)[(n//4)%4]
    hubs=(n//16+n//4+n)%4; seed=202611+7919*n
    B,E,mask,caps=core(H,seed,hubs); A=adjacency(E)
    L=lengths(H,E,A,h,seed+101)
    odd=min(distance(A,L,u,u,1) for u in range(len(A)))
    ordinary=min(w+distance(A,L,u,v,None,j) for j,((u,v),w) in enumerate(zip(E,L)))
    assert odd>=h
    if odd==inf or ordinary>=odd: bad["bipartite or ordinary-girth case"]+=1; continue
    chi=lp(B,E,L)
    record=(H,hubs,mask,caps,tuple(L),ordinary,odd,chi)
    retained.append(record)
    if chi is None: bad["uncertified LP"]+=1
    else:
        # Loss in effective k relative to the shortest odd cycle; a hit needs loss>1.
        loss=F(odd-1,2)-1/(chi-2)
        assert loss>=0
        hist[odd,loss]+=1
        if odd not in best or loss>best[odd][0]:
            best[odd]=loss,record
            if loss: print("improved: n,h,chi,loss",n,odd,chi,loss,flush=True)
        if loss>1:
            print("COUNTEREXAMPLE (H,hub-mask,diagonal-bitmask,cap-orientations,length-vector,g,odd,chi):",record,flush=True)
            print("FULL SUBDIVIDED CORE",list(zip(E,L)),flush=True); break
    if monotonic()-start>235: break
print("exact histogram (odd girth,loss,count):",[(o,str(v),c) for (o,v),c in sorted(hist.items())])
print("skips:",bad,"retained length vectors:",len(retained))
for odd,(loss,rec) in sorted(best.items()):
    print("best complete record:",rec)
```
