```python
from fractions import Fraction as F
from collections import Counter
from math import inf, lcm
from heapq import heappop, heappush
from time import monotonic
import random
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Attack gluing along a unit four-cycle. At effective parameter K the palette
# is 2K+1. Prescribe equal opposite-pair deficits t=1/3 on the seam. Every
# successful half then glues to every other successful half in any rotation.
def half(H, hub, mask, cap):
    ring=lambda i: list(range(4*i,4*i+4))
    B=[ring(i)+ring(i+1) for i in range(H)]
    E=[(4*i+j,4*i+(j+1)%4) for i in range(H+1) for j in range(4)]
    E += [(4*i+j,4*i+4+j) for i in range(H) for j in range(4)]
    for i in range(H):
        for j in range(4):
            s=(j+1)%4
            E.append((4*i+s,4*i+4+j) if mask>>(4*i+j)&1 else (4*i+j,4*i+4+s))
    if hub:
        v=4*(H+1); B.append(ring(H)+[v]); E.extend((u,v) for u in ring(H))
    else: E.append((4*H+cap,4*H+cap+2))
    return B,E

def adj(E):
    A=[[] for _ in range(max(max(e) for e in E)+1)]
    for j,(u,v) in enumerate(E): A[u].append((v,j)); A[v].append((u,j))
    return A

def dist(A,L,s,t,p,skip=-1,cut=inf):
    Q=[(0,s,0)]; seen=set()
    while Q:
        z,u,r=heappop(Q)
        if z>=cut: break
        if (u,r) in seen: continue
        seen.add((u,r))
        if u==t and r==p: return z
        for v,j in A[u]:
            if j==skip: continue
            w=L[j]; rr=(r+w)&1
            if (v,rr) not in seen and z+w<cut: heappush(Q,(z+w,v,rr))
    return inf

def descend(E,A,L,h,R):
    active=list(range(4,len(E))); balanced=R.random()<.45
    while active:
        R.shuffle(active); nxt=[]
        for j in active:
            w=L[j]; base=1 if w&1 else 2
            de=dist(A,L,*E[j],1-w%2,j,h-base)
            floor=base if de==inf else max(base,h-de)
            assert floor<=w and (floor-w)%2==0
            L[j]=max(floor,w-2) if balanced else floor
            if L[j]>floor: nxt.append(j)
        active=nxt
    return tuple(L)

# Maximize K with prescribed t, or with a free common deficit for a
# quarter-turned double. Each row has integer coefficients.
def optimize(B,E,L,free=False):
    ns=[1<<len(b) for b in B]; offs=np.cumsum([0]+ns[:-1]); K=sum(ns); t=K+1
    eq=([],[],[],[]); ub=([],[],[],[])
    def row(D,terms,rhs):
        I,J,V,b=D; i=len(b); b.append(rhs)
        for cols,v in terms:
            if v:
                cols=list(cols); I.extend([i]*len(cols)); J.extend(cols); V.extend([v]*len(cols))
    pats=[np.arange(n) for n in ns]
    M=[{u:(pats[i]&(1<<s))!=0 for s,u in enumerate(bag)} for i,bag in enumerate(B)]
    def cols(i,m): return offs[i]+pats[i][m]
    row(eq,[(pats[0],1),([K],-2)],1)
    seen=set()
    for i,bag in enumerate(B):
        for u in bag:
            if u not in seen:
                row(eq,[(cols(i,M[i][u]),1),([K],-1)],0); seen.add(u)
        if i:
            seam=sorted(set(bag)&set(B[i-1]))
            def groups(j):
                z=sum((M[j][v].astype(int)<<s for s,v in enumerate(seam)),np.zeros(ns[j],int))
                return [cols(j,z==m) for m in range(1<<len(seam))]
            for x,y in zip(groups(i-1),groups(i)): row(eq,[(x,1),(y,-1)],0)
    for (u,v),w in zip(E,L):
        i=next(i for i,X in enumerate(M) if u in X and v in X)
        z=cols(i,M[i][u]&M[i][v])
        row(ub,[(z,1)],w//2) if w%2 else row(ub,[(z,-1),([K],1)],w//2)
    for u,v in [(0,2),(1,3)]:
        row(eq,[(cols(0,M[0][u]&M[0][v]),1),([K],-1),([t],1)],0)
    if not free: row(eq,[([t],3)],1)
    def mat(D):
        I,J,V,b=D
        return coo_matrix((V,(I,J)),shape=(len(b),t+1),dtype=np.int64).tocsr(),np.array(b,dtype=np.int64)
    A,b=mat(eq); U,g=mat(ub); c=np.zeros(t+1,dtype=np.int64); c[K]=-1
    r=linprog(c,A_eq=A,b_eq=b,A_ub=U,b_ub=g,bounds=(0,None),method="highs-ds")
    if not r.success: return None
    def ints(x,m):
        f=[F(float(z)).limit_denominator(m) if z else F(0) for z in x]
        D=lcm(*(v.denominator for v in f))
        return [v.numerator*(D//v.denominator) for v in f],D
    def mv(A,x):
        T=A.tocoo(); out=[0]*A.shape[0]
        for i,j,z in zip(T.row.tolist(),T.col.tolist(),T.data.tolist()):
            if x[j]: out[i]+=z*x[j]
        return out
    for m in (10000,1000000):
        x,D=ints(r.x,m)
        if min(x)<0 or mv(A,x)!=[int(v)*D for v in b] or any(z>int(v)*D for z,v in zip(mv(U,x),g)): continue
        y,D2=ints(np.r_[r.eqlin.marginals,r.ineqlin.marginals],m); s,u=y[:len(b)],y[len(b):]
        if max(u)>0 or any(a+b0>int(v)*D2 for a,b0,v in zip(mv(A.T,s),mv(U.T,u),c)): continue
        k=F(x[K],D)
        if -k==F(sum(a*int(v) for a,v in zip(s,b))+sum(a*int(v) for a,v in zip(u,g)),D2):
            return k,F(x[t],D),(D2,[(i,v) for i,v in enumerate(y) if v])
    return None

# Include both halves of the previous strongest example before mutating.
def previous_halves():
    L=(5,2,1,1,5,3,1,5,1,1,1,1,1,3,5,1,5,1,1,5,1,1,5,5,2,1,5,2,5,5,1,5,5,3,2,1,1,4,1,1,5,5,1,3,1,5,1,1,3,1,5,1,5,1)
    _,X=half(4,False,24602,0)
    E=X[:-1]+[(0,2),X[-1]]
    assert len(E)==len(L)
    W={tuple(sorted(e)):w for e,w in zip(E,L)}
    for side in (-1,1):
        cv=lambda u: 4*(2+side*(u//4))+u%4
        for mask in range(256):
            spec=(2,0,mask,0); _,edges=half(*spec)
            keys=[tuple(sorted((cv(u),cv(v)))) for u,v in edges]
            if all(key in W for key in keys):
                yield spec,tuple(W[key] for key in keys); break

start=monotonic(); initial=list(previous_halves()); assert len(initial)==2
targets=(7,9,11,13); pool={h:[] for h in targets}; retained={h:{} for h in targets}
skips=Counter(); hit=False
for n in range(1000):
    if n and monotonic()-start>221: break
    h=7 if n<2 else targets[(n-2)%4]
    R=random.Random(137137+10007*n)
    if n<2:
        spec,L=initial[n]; B,E=half(*spec); A=adj(E)
    elif pool[h] and R.random()<.56:
        _,spec,old=R.choice(pool[h]); B,E=half(*spec); A=adj(E); L=list(old)
        # Reopen a contiguous band or a dispersed set of paths, allowing
        # parity changes. Reset lengths >=h before the metric descent.
        if R.random()<.5:
            i=R.randrange(spec[0]+1)
            change=[j for j,(u,v) in enumerate(E) if j>=4 and i in (u//4,v//4)]
        else:
            prob=R.uniform(.1,.55); change=[j for j in range(4,len(E)) if R.random()<prob]
        for j in change: L[j]=h+R.randrange(2)
        L=descend(E,A,L,h,R)
    else:
        H=R.choice([1,2,2,3,3,4,5]); spec=(H,R.randrange(2),R.getrandbits(4*H),R.randrange(2))
        B,E=half(*spec); A=adj(E); bias=R.choice([.2,.4,.6,.8,1])
        L=[1]*4+[h+int(R.random()>bias) for _ in E[4:]]
        L=descend(E,A,L,h,R)
    key=(spec,L)
    if key in retained[h]: skips["duplicate"]+=1; continue
    odd=min(dist(A,L,u,u,1) for u in range(len(A))); assert odd>=h
    if odd!=h: skips["odd girth not exactly target"]+=1; continue
    result=optimize(B,E,L)
    if result is None: skips["uncertified"]+=1; continue
    k,t,_=result; assert t==F(1,3)
    retained[h][key]=(odd,k)
    if not pool[h] or k<pool[h][0][0]:
        print("new minimum K at common seam: n,h,K,chi upper",n,h,k,2+1/k,flush=True)
    pool[h].append((k,spec,L)); pool[h].sort(); del pool[h][10:]
    if k<F(h-3,2):
        qr=optimize(B,E,L,True)
        if qr and qr[0]<F(h-3,2):
            print("HIT: quarter-turned double, odd girth, spec, edges with lengths, certified K,t,dual:",h,spec,list(zip(E,L)),qr,flush=True)
            hit=True; break
print("skips",skips)
for h in targets:
    if not pool[h]: continue
    k,spec,L=pool[h][0]; B,E=half(*spec); qr=optimize(B,E,L,True); m=len(retained[h])
    # At K=t=1/3, a (5:1)-coloring with four distinct seam colors
    # follows by shifting the four ring colors by two at each band, using
    # color five on the hub and extending along each private path.
    # Convexity at fixed t gives feasibility at every intermediate K.
    print("h, distinct records, unordered pairs incl self, exact common-profile K minimum, uniform chi bound, worst-half quarter-turn chi:",
          h,m,m*(m+1)//2,k,2+1/k,2+1/qr[0] if qr else None)
    print("worst half: (bands,hub,diagonal mask,cap orientation), full length vector, odd girth:",spec,L,h)
```
