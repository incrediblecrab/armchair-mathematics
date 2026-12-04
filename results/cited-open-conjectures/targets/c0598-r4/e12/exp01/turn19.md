```python
from itertools import combinations as C, combinations_with_replacement as CR, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter, defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool
import numpy as np

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
def add(A,z):
    return tuple(a|((z>>i&1)<<len(A)) for i,a in enumerate(A))+(z,)
def induced_path(A,U):
    vs=list(bits(U))
    if sorted((A[i]&U).bit_count() for i in vs)!=[1,1,2,2,2,2]: return False
    H=U&-U
    while True:
        t=H|U&reduce(or_,(A[i] for i in bits(H)),0)
        if t==H: return t==U
        H=t
def sig(A,I):
    return sum((A[j]>>i&1)<<k for k,(i,j) in enumerate(C(I,2)))
# Direct connectedness/degree test on all labelled graphs of order six.
f,g=defaultdict(set),defaultdict(set)
edges=list(C(range(6),2)); paths=0
for ee in C(range(15),5):
    A=[0]*6
    for k in ee:
        i,j=edges[k]; A[i]|=1<<j; A[j]|=1<<i
    if induced_path(A,63):
        paths+=1
        f[sig(A,range(5))].add(A[5]&31)
        g[sig(A,range(4))].add((A[4]&15,A[5]&15,A[5]>>4&1))
assert paths==360
@lru_cache(None)
def lift(I):
    return [sum(1<<j for i,j in enumerate(I) if z>>i&1) for z in range(1<<len(I))]
def masks(A):
    U=set(range(1<<len(A)))
    for I in C(range(len(A)),5):
        S=sig(A,I)
        if S in f:
            L=lift(I); bad={L[z] for z in f[S]}
            U={z for z in U if z&L[-1] not in bad}
    return sorted(U)
def statuses(A):
    rem=((1<<len(A))-1)&~(64|A[6]); parts=[]
    while rem:
        h=rem&-rem
        while True:
            t=h|rem&reduce(or_,(A[i] for i in bits(h)),0)
            if t==h: break
            h=t
        parts.append(h); rem^=h
    return [h for m in range(1<<len(parts))
            if (h:=sum(parts[i] for i in bits(m)))&136==136]

def one_sided(A,H):
    n=len(A); Z=masks(A); out=((1<<n)-1)&~(64|A[6]|H)
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not(h==0 and z&H or h==1 and (z&out or z&11==9))]
    K=n+len(ty); bad=defaultdict(int)
    for I in C(range(n),4):
        S=sig(A,I)
        if S not in g: continue
        L=lift(I); groups=defaultdict(list)
        for z in Z: groups[z&L[-1]].append(z)
        for a,b,e in g[S]:
            for z in groups[L[a]]:
                for w in groups[L[b]]: bad[z,w]|=1<<e
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,K)]
    named=[v.copy() for v in N[:n]]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        put=sol.add_clause; var=pool.id; one=var(); put([one])
        use=[one]*n+[var() for _ in ty]
        for i,(z,h) in enumerate(ty,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,t) in enumerate(ty,n):
                b=bad[z,w]|(2 if {h,t}=={0,1} else 0)
                if i<j and b==3: put([-use[i],-use[j]])
                if not b&2: N[i].add(j)
        def conj(vs):
            vs=set(vs)
            if -one in vs: return -one
            vs.discard(one)
            if not vs: return one
            if len(vs)==1: return vs.pop()
            v=var()
            for u in vs: put([-v,u])
            return v
        def disj(vs):
            vs=set(vs)
            if one in vs: return one
            vs.discard(-one)
            if not vs: return -one
            if len(vs)==1: return vs.pop()
            v=var(); put([-v,*vs]); return v
        rows=list(CR(range(n),3)); ix={c:k for k,c in enumerate(rows)}
        idx=lambda d:ix[tuple(sorted(d))]
        @lru_cache(None)
        def dest(c):
            return {idx(d) for d in product(*(named[i] if i<n else bits(ty[i-n][0]) for i in c))}
        safe=[set(range(K))-set.union(*(N[j] for j in c)) for c in rows]
        @lru_cache(None)
        def W(c,i,d):
            if i not in safe[c]: return -one
            if not d: return use[i]
            return conj([use[i],*(reply(m,i,d-1) for m in dest(rows[c]))])
        @lru_cache(None)
        def reply(m,i,d):
            return disj(W(m,j,d) for j in N[i]&safe[m])
        @lru_cache(None)
        def mixed(c,i,p,d):
            if i<n and i in N[p] or i>=n and bad[ty[p-n][0],ty[i-n][0]]&1: return -one
            if not d: return use[i]
            return conj([use[i],*(reply(m,i,d-1) for m in dest((*c,p)))])
        caps={}
        for sx,sy in ((5,2),(4,3),(3,4),(2,5)):
            gv=caps[sx,sy]=var()
            for side,b in ((2,sx),(1,sy)):
                b-=sum(A[i]&3==side for i in bits(H))
                L=[use[j] for j,(z,t) in enumerate(ty,n) if t==1 and z&3==side]
                if b<0: put([-gv])
                elif len(L)>b:
                    for cl in CardEnc.atmost(L,bound=b,vpool=pool).clauses: put([-gv]+cl)
        ans={}
        for h in range(2,7):
            if len(ans)==len(caps): break
            core=[W(idx(c),i,h-off) for c,i,off in
                  [((6,0,1),3,0),((0,1,2),4,1),((1,2,3),5,2)]]
            multi=var()
            for p,(z,k) in enumerate(ty,n):
                if k!=1 or z&11!=10: continue
                choices=[]
                for s in N[3]-N[0]-N[1]-{3,p}:
                    ws=mixed((0,1),s,p,h-1)
                    if ws==-one: continue
                    opts=[mixed((1,3),t,p,h-2) for t in (N[s]&N[0])-N[1]-N[3]-{s,p,0}]
                    choices.append(conj((ws,disj(opts))))
                put([-multi,-use[p],disj(choices)])
            for key,cap in caps.items():
                if key in ans: continue
                if not sol.solve(assumptions=[cap,*core,-multi]): ans[key]=(h,'named')
                elif not sol.solve(assumptions=[cap,*core,multi]): ans[key]=(h,'all-touch')
        W.cache_clear(); reply.cache_clear(); mixed.cache_clear(); dest.cache_clear()
        return {key:ans.get(key,('>6','')) for key in caps}

cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
for vm in (35,19,51):
    B=add(cycle,vm); ct=defaultdict(Counter)
    for q in masks(B):
        if q&75!=1: continue
        A=add(B,q)
        for H in statuses(A):
            for split,result in one_sided(A,H).items(): ct[split][result]+=1
    print("one-sided v-mask",vm,"first impossible staggered root depth",dict(ct),flush=True)

# Check a concrete graph where BOTH rotated totals exceed seven.
A=cycle
for z in (51,45,118): A=add(A,z)
classes=[[i] for i in range(len(A))]; n=len(A)
for i,size in ((2,4),(7,3),(3,8),(4,8)):
    classes[i]+=list(range(n,n+size-1)); n+=size-1
B=[0]*n
for i in range(len(A)):
    for j in bits(A[i]):
        for u in classes[i]:
            for v in classes[j]: B[u]|=1<<v
def split(v,x,y,r):
    free=((1<<n)-1)&~(B[v]|1<<v); H=1<<r
    while True:
        t=H|free&reduce(or_,(B[i] for i in bits(H)),0)
        if t==H: return ((H&B[x]&~B[y]).bit_count(),(H&B[y]&~B[x]).bit_count())
        H=t
def full(k):
    N=np.array([a|1<<i for i,a in enumerate(B)],dtype=np.uint32)
    closed=[list(bits(int(a))) for a in N]
    W=np.full((n,)*k,(1<<n)-1,dtype=np.uint32)
    for d in range(k):
        sh=[1]*k; sh[d]=n; W&=~N.reshape(sh)
    ix=tuple(np.array(z) for z in zip(*CR(range(n),k))); hist=[]
    while True:
        hist.append(int(np.count_nonzero(W[ix])))
        pre=np.zeros_like(W)
        for i in range(n): pre|=np.where((W>>i)&1,N[i],np.uint32(0))
        for d in range(k):
            Q=np.moveaxis(pre,d,0)
            pre=np.moveaxis(np.stack([np.bitwise_and.reduce(Q[g],axis=0) for g in closed]),0,d)
        V=W&pre
        if np.array_equal(V,W): return hist
        W=V
print("explicit cross-check, order",n,"induced P6 count",
      sum(induced_path(B,sum(1<<j for j in I)) for I in C(range(n),6)),
      "original and rotated splits",[split(*z) for z in ((6,1,0,3),(1,0,2,4),(2,1,3,5))],
      "nonempty initial rows 1/2/3 cops",[full(k) for k in (1,2,3)],flush=True)
```
