```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Audit two dependencies of the four-set exclusion without importing
# any failed literals, type counts, or P5-antineighborhood exclusions.
# The path tests apply only to a minimum counterexample to the requested
# hypothesis. A fold N(v) subset N[w] preserves this class: replace v
# by w in the connected dominating set if necessary.
def graph(n,edges):
    A=[0]*n
    for i,j in edges:A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
Fany=F.any(axis=1)
@lru_cache(None)
def pp(b,q):
    T=np.arange(1<<b,dtype=np.int32)
    return sum(((T>>i)&1)<<j for j,i in enumerate(q))
@lru_cache(None)
def cop(b):
    cs=list(CR(range(b),3));return cs,{c:i for i,c in enumerate(cs)}
O=[tuple(j for j in range(4) if j!=d) for d in range(4)]
E=list(C(range(4),2));noncycle=set()
for h in range(64):
    a=graph(4,[e for j,e in enumerate(E) if h>>j&1])
    v=1
    for _ in range(3):
        for i in tuple(bits(v)):v|=a[i]
    if v==15 and sorted(m.bit_count() for m in a)!=[2]*4:noncycle.add(h)

def audit(label,root,s):
    t0=time.monotonic();b0=len(root);low=(1<<b0)-1
    cycle=s is None
    def mark(t):
        k=t&15
        return k in (1,2,4,8) and ((t>>4)|(k))&15==15
    def build(a,parent,jpin):
        b=len(a);T=np.arange(1<<b,dtype=np.int32)
        if cycle:ok=(T&15)!=0
        elif s<3:ok=(T&31)!=0
        else:ok=((T&31)!=0)|((T&224)==224)
        if parent is not None:
            ok&=np.isin(T&low,parent[1])
            if not cycle and s==3 and jpin&31==0:
                ok&=((T&31)!=0)|((T>>b0)!=0)
            qs=(q+(b-1,) for q in C(range(b-1),4))
        else:qs=C(range(b),5)
        for q in qs:
            h=code(a,q)
            if Fany[h]:ok&=~F[h,pp(b,q)]
        T=T[ok];n=len(T);ww=(n+7)//8
        P=np.full((2,n,ww),255,np.uint8)
        for q in C(range(b),4):
            h=code(a,q);ff=F2[:,h]
            if not ff.any():continue
            u=pp(b,q)[T]
            P&=~np.packbits(ff[:,:,u],axis=2,bitorder="little")[:,u,:]
        f=(1<<n)-1
        R=[[int.from_bytes(row.tobytes(),"little")&f for row in P[e]] for e in range(2)]
        if not cycle and s==3:
            anti=pack((T&31)==0)
            for i in bits(anti):R[0][i]&=~anti
        B=[m|1<<v|(pack((T>>v)&1)<<b) for v,m in enumerate(a)]
        B.extend(int(t)|1<<(b+j)|(R[1][j]<<b) for j,t in enumerate(T))
        cs,ix=cop(b);steps=[tuple(bits(m|1<<i)) for i,m in enumerate(a)]
        M=[tuple(sorted({ix[tuple(sorted(t))] for t in product(*(steps[i] for i in c))}))
           for c in cs]
        return a,T,B,M,R
    base=build(root,None,None)
    a,T0,B,M,pair=base;n=len(T0);ids={int(t):i for i,t in enumerate(T0)}
    sv=Solver(name="g4");seen=set();cnt=Counter()
    def add(guard,S,tag):
        if guard>=0 and S>>guard&1:return
        key=(guard,S)
        if key in seen:return
        seen.add(key);cnt[tag]+=1
        sv.add_clause(([-guard-1] if guard>=0 else [])+[i+1 for i in bits(S)])
    for i in range(n):
        for j in range(i+1,n):
            if not (pair[0][i]|pair[1][i])>>j&1:
                sv.add_clause([-i-1,-j-1]);cnt['incompatible']+=1
    def allowed():
        return sum(1<<i for i in range(n) if sv.solve(assumptions=[i+1]))
    def test(g,guard,allows,old):
        a,T,B,M,_=g;b=len(a);fp=(1<<b)-1;cs,ix=cop(b)
        parents=[ids[int(t)&low] for t in T]
        projbits=[1<<i for i in parents]
        @lru_cache(None)
        def project(m):
            r=0
            for j in bits(m):r|=projbits[j]
            return r
        legal=sum(1<<j for j,i in enumerate(parents) if allows>>i&1)
        full=fp|(legal<<b)
        L=[full&~(B[i]|B[j]|B[k]) for i,j,k in cs]
        if old is not None:
            for c,om in zip(cop(b0)[0],old):
                v=om>>b0
                L[ix[c]] &= ((om&low)|((v>>guard&1)<<b0)|
                             (sum(1<<j for j,i in enumerate(parents) if v>>i&1)<<b))
        req=[]
        if cycle:
            may=sum(1<<j for j,t in enumerate(T) if mark(int(t)))
            for d,c in enumerate(O):
                mask=1<<(4+d)
                if guard>=0 and mark(int(T0[guard])) and (T0[guard]&15)==1<<d:
                    mask|=1<<b0
                L[ix[c]] &= mask|(may<<b)
                req.append((ix[c],4+d))
        while True:
            if not all(L) or not all(L[i]>>r&1 for i,r in req):
                add(guard,0,'game contradiction');return None
            pre={}
            for m in set(L):
                v=0
                for j in bits(m):v|=B[j]
                pre[m]=v
            R=[pre[m] for m in L];U=L.copy()
            for i,ds in enumerate(M):
                v=L[i]
                for d in ds:
                    v&=R[d]
                    if not v:break
                U[i]=v
            if U==L:break
            L=U
        def need(m,tag):
            if not m&fp:add(guard,project(m>>b),tag)
        for m in L:need(m,'opening')
        for c,r in req:
            for j in M[c]:need(L[j]&B[r],'required reply')
        for i,j in permutations(range(b),2):
            # B[i] is closed; do not allow i itself as a private witness.
            need(full&B[i]&~(1<<i)&~B[j],'fold')
        if cycle:
            for q in C(range(b),4):
                if code(a,q) not in noncycle:continue
                m=full
                for v in q:m&=~B[v]
                need(m,'noncycle dominating core')
        return L
    previous=None;alive=(1<<n)-1;child={}
    print(label,'one-extra types',n,flush=True)
    for it in range(8):
        if not sv.solve():break
        old=test(base,-1,alive,None)
        if old is None or not sv.solve():break
        for j in bits(alive):
            if not sv.solve(assumptions=[j+1]):continue
            if j not in child:child[j]=build(extend(root,int(T0[j])),base,int(T0[j]))
            # Restrict to types that can coexist with this particular pin
            # according to its two-vertex compatibility, not a SAT model.
            test(child[j],j,alive&(pair[0][j]|pair[1][j]),old)
            if not sv.solve():break
        if not sv.solve():break
        a1=allowed()
        print('  round',it+1,'possible',a1.bit_count(),'clauses',sum(cnt.values()),flush=True)
        if a1==alive and previous==len(seen):break
        previous=len(seen);alive=a1
    print(label,'UNSAT' if not sv.solve() else 'unresolved',
          dict(cnt),'seconds',round(time.monotonic()-t0,1),flush=True)
    sv.delete()

for s in (0,1,2,3):
    audit("P5 with "+("at least 3" if s==3 else str(s))+" clique antineighbors",
          graph(5+s,[(j,j+1) for j in range(4)]+list(C(range(5,5+s),2))),s)
audit("C4 with marked private K4, no other connected dominating core type",
      graph(8,[(0,1),(1,2),(2,3),(3,0)]+[(i,i+4) for i in range(4)]+list(C(range(4,8),2))),None)
```
