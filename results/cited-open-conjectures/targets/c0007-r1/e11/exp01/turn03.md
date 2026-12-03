```python
from itertools import combinations as comb
from functools import lru_cache
from collections import Counter
from threading import Timer
import numpy as np
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def tables():
    h=np.arange(32768,dtype=int)
    tabs=[]
    for n in (6,7):
        E={p:((h>>i)&1).astype(bool) for i,p in enumerate(comb(range(6),2))}
        if n==7:
            for i in range(6): E[i,6]=np.ones(len(h),bool)
        ok=np.ones(len(h),bool)
        X,Y=np.zeros((2,len(h)),np.int16)
        def bit(z,i): return z.astype(np.int16)<<i
        if n==6:
            for c,d,e in comb(range(n),3): X|=bit(E[c,d]&E[c,e],e)
            for b,c,d,e,f in comb(range(n),5): Y|=bit(E[b,f]&E[b,e]&E[c,e]&E[c,d],f)
        else:
            for b,c,d,e in comb(range(n),4): X|=bit(E[b,e]&E[c,e]&E[c,d],b)
            for c,d in comb(range(n),2): Y|=bit(E[c,d],c)
        for a,b,c,d,e,f in comb(range(n),6):
            ok &= ~(E[a,f]&E[b,f]&E[b,e]&E[c,e]&E[c,d])
        @lru_cache(None)
        def gain(x,y):
            best=max(0,n-(y.bit_count() if n==6 else (x&~1).bit_count())-4)
            for q in range(1<<n):
                if n==6:
                    if q&y: continue
                    z=q&x
                    bad=y|(q&(-2*(z&-z)) if z else 0)
                else:
                    if (q&(q-1))&x: continue
                    c=(q&y).bit_length()-1
                    bad=(x|(q&((1<<max(0,c))-1)))&~1
                best=max(best,q.bit_count()+n+1-bad.bit_count()-8)
            return best
        D=np.full(len(h),-1,dtype=np.int8)
        for i in np.flatnonzero(ok): D[i]=gain(int(X[i]),int(Y[i]))
        t=[]
        for d in (0,1):
            m=D>d
            for j in range(15): m &= ((h&(1<<j))!=0)|(D[h|(1<<j)]<=d)
            ms=list(map(int,h[m]))
            a=np.ones(len(h),bool)
            for v in ms: a &= (h & (32767^v))!=0
            assert np.array_equal(a,D<=d)
            t.append(ms)
        tabs.append((D,t))
    return tabs

tabs=tables()
pool=IDPool()
C=[]
def new(): return pool.id()
zero=new(); C.append([-zero])
def OR(xs):
    xs=[x for x in xs if x!=zero]
    if not xs: return zero
    if len(xs)==1: return xs[0]
    t=new(); C.append([-t]+xs); C.extend([t,-x] for x in xs); return t
def AND(*xs): return -OR([-x for x in xs])
def bound(xs,k,lower=False,guard=()):
    xs=list(xs)
    enc=(CardEnc.atleast if lower else CardEnc.atmost)(lits=xs,bound=k,vpool=pool,encoding=EncType.seqcounter)
    C.extend(list(guard)+cl for cl in enc.clauses)

A=range(1,19); N=range(19,25); V=range(1,26); L=range(1,7)
E={p:new() for p in comb(V,2) if p[1]<=6 or p[1]>=19}
for i in range(1,25): C.append([E[i,25] if i>=19 else -E[i,25]])
slack=new(); side=new()
blocks=[list(comb(L,2)),list(comb(N,2))]
for k,(_,tab) in enumerate(tabs):
    for d,ms in enumerate(tab):
        for m in ms:
            q=[E[p] for j,p in enumerate(blocks[k]) if not m>>j&1]
            if d==1: C.append(q)
            else: C.extend((q+[slack],q+[side if k==0 else -side]))

S={b:(new() if b<=15 else zero) for b in A}
for b,c,d,e in comb(L,4):
    C.append([S[b],-E[b,e],-E[c,e],-E[c,d]])
for f in N:
    for b in range(1,16):
        for a in range(1,b): C.append([-S[b],-E[b,f],-E[a,f]])
for q in comb(L,4): C.append([E[p] for p in comb(q,2)])
for q in comb(N,3): C.append([E[p] for p in comb(q,2)])
for q in comb(V,5):
    es=list(comb(q,2))
    if all(p in E for p in es): C.append([E[p] for p in es])
for q in comb(V,6):
    a,b,c,d,e,f=q; ps=((a,f),(b,f),(b,e),(c,e),(c,d))
    if all(p in E for p in ps): C.append([-E[p] for p in ps])
for u,v in comb(N,2):
    bound([OR([E[i,u],E[i,v]]) for i in A],6,True,[E[u,v]])
for v in N:
    bound([e for p,e in E.items() if v in p],6,True)

# Exact tail of the row-min, column-max, row-min, column-min peeling.
# r,h record existence of prefix edges in each row before passes 1,3.
# h implies AP4 start, but is NOT equivalent to AP4 start.
r={b:(new() if b<=17 else zero) for b in A}
h={b:(new() if b<=15 else zero) for b in A}
for b in A:
    C.extend(([-h[b],S[b]],[-S[b],r[b]]))
def peel(H,idx,desc,initial):
    K={}; occ={}
    for i in V:
        seen=initial.get(i,zero)
        for p in sorted((p for p in H if p[idx]==i),reverse=desc):
            K[p]=AND(H[p],seen)
            seen=OR([seen,H[p]])
        occ[i]=seen
    return K,occ

P={p:e for p,e in E.items() if p[1]<=6}
P1,p1=peel(P,0,False,{})
P2,p2=peel(P1,1,True,{})
P3,p3=peel(P2,0,False,{})
_,p4=peel(P3,1,False,{})
for b in L: C.extend(([-p1[b],r[b]],[-p3[b],h[b]]))
T={p:e for p,e in E.items() if p[1]>=19}
T1,t1=peel(T,0,False,r)
T2,t2=peel(T1,1,True,{})
T3,t3=peel(T2,0,False,h)
T4,t4=peel(T3,1,False,{})
for p,e in T4.items(): C.append([-e])
for (b,f),e in T3.items():
    for a in range(1,b): C.append([-e,-E[a,f]])
slots=[t1[i] for i in range(1,25)]+[t3[i] for i in range(1,23)]
slots += [t2[i] for i in range(19,26)]+[t4[i] for i in range(19,26)]
slots += [p2[i] for i in range(3,7)]+[p4[i] for i in range(5,7)]
# Remaining unobserved pass-2 and pass-4 column slots of A: 7,...,18.
extra=[new() for _ in range(24)]
slots+=extra
assert len(slots)==90
bound([-v for v in slots],1)
for v in slots: C.append([slack,v])
C.append([-slack]+[-v for v in slots])
prefix=list(r.values())[:17]+list(h.values())[:15]+[p2[i] for i in range(3,7)]+[p4[i] for i in range(5,7)]+extra
bound(prefix,58,True)
bound(prefix,61)
bound(prefix,60,False,[-slack])
print("abstract projection variables,clauses",pool.top,len(C),flush=True)

for budget in (90,89):
    stats=Counter(); models={}; unknown=[]; excluded=[]
    with Glucose4(bootstrap_with=C) as sol:
        for missing in comb(range(2,16),2):
            ass=[slack if budget==89 else -slack]+[(-S[i] if i in missing else S[i]) for i in range(1,16)]
            timer=Timer(.95,sol.interrupt);timer.start()
            try: ans=sol.solve_limited(assumptions=ass,expect_interrupt=True)
            finally: timer.cancel();timer.join();sol.clear_interrupt()
            stats[str(ans)]+=1
            if ans is False: excluded.append(missing)
            if ans is None: unknown.append(missing)
            if ans:
                M=set(sol.get_model())
                pair=tuple(sum(1<<j for j,p in enumerate(bl) if E[p] in M) for bl in blocks)
                d=[int(tabs[k][0][m]) for k,m in enumerate(pair)]
                assert min(d)>=0 and sum(d)<=90-budget
                models[missing]=pair
    print("budget",budget,"projection",stats,"UNSAT",excluded,"UNKNOWN",unknown,flush=True)
    if models:
        print("sample (missing starts, left/right blue masks):",
              [(s,tuple(map(hex,p))) for s,p in list(models.items())[:4]],flush=True)
```
