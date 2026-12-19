```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import math, time
import numpy as np

@lru_cache(None)
def words(k):
    if k==1: return ((0,),)
    return tuple(p+(c,) for p in words(k-1) for c in range(min(4,max(p)+2)))

@lru_cache(None)
def basis(k):
    W=words(k)
    P=[[0]*4 for _ in range(k)]
    for j,w in enumerate(W):
        for i,c in enumerate(w): P[i][c]|=1<<j
    return (1<<len(W))-1,P

@lru_cache(None)
def factor(k,t,scope):
    full,P=basis(k)
    p=tuple(v for v in scope if v<k)
    q=tuple(v for v in scope if v>=k)
    L=[full]*16
    for s in combinations(range(4),t-1):
        m=sum(1<<c for c in s)
        a=0
        for v in p:
            for c in range(4):
                if c not in s: a|=P[v][c]
        for u in range(16):
            if not u&~m: L[u]&=a
    return (q,np.array(L,dtype=object)[used(len(q))]) if q else ((),L[0])

@lru_cache(None)
def used(n):
    if not n: return np.array(0,dtype=np.uint8)
    return used(n-1)[...,None] | np.array([1,2,4,8],dtype=np.uint8)

def eliminate(k,A):
    a=basis(k)[0]
    for q,b in A:
        if not q: a &= b
    A=[(q,b) for q,b in A if q]
    while a and A:
        vs={v for q,b in A for v in q}
        x=min(vs,key=lambda v:(len({w for q,b in A if v in q for w in q}),v))
        bucket=[(q,b) for q,b in A if x in q]
        A=[(q,b) for q,b in A if x not in q]
        S=sorted({w for q,b in bucket for w in q})
        val=None
        for q,b in bucket:
            b=b.reshape(tuple(4 if v in q else 1 for v in S))
            val=b if val is None else val&b
        val=np.bitwise_or.reduce(val,axis=S.index(x))
        S.remove(x)
        if S: A.append((tuple(S),val))
        else: a &= int(val)
    return a

def zipper(k,n,steps):
    a=0;b=k;F=[]
    for i in range(n-2):
        if i in steps:
            F.append((a,a+1,b)); a+=1
        else:
            F.append((a,b,b+1)); b+=1
    assert (a,b)==(k-1,n-1)
    return tuple(F)

def shore(k,n,F):
    E=sorted({e for f in F for e in combinations(f,2)})
    N=[tuple(sorted(w for e in E if v in e for w in e if w!=v)) for v in range(n)]
    assert not any(v<k and u+1<v for u,v in E)
    fm=[sum(1<<v for v in f) for f in F]
    distinct={sum(1<<i for i,f in enumerate(fm) if not f&(u<<k)) for u in range(1<<(n-k))}
    rows={}
    for m in sorted(distinct,reverse=True):
        t=0; neq=set(); large=[]
        for i,f in enumerate(F):
            if m>>i&1:
                t|=fm[i]; neq.update(combinations(f,2))
        for v in range(k,n):
            if not t>>v&1:
                if len(N[v])<=3: neq.update(combinations(N[v],2))
                else: large.append(factor(k,3,N[v]))
        w=eliminate(k,large+[factor(k,2,e) for e in sorted(neq)])
        rows.setdefault((w,t%(1<<k)),m)
    R=[]
    for (w,t),m in sorted(rows.items(),key=lambda z:(z[0][0].bit_count(),-z[0][1].bit_count())):
        if not any((a&w)==a and (u&t)==t for a,u,_ in R): R.append((w,t,m))
    return R,len(distinct),any(len(N[i])==len(N[i+1])==3 for i in range(k,n-1))

def catalog(k):
    # Auxiliary proper plane disks whose boundary is exactly the seam plus
    # closing edge. Dissect the polygon; put a hub in each nontriangular cell.
    full,P=basis(k)
    @lru_cache(None)
    def cell(V):
        good=0
        for i,w in enumerate(words(k)):
            if (all(w[a]!=w[b] for a,b in zip(V,V[1:]+V[:1]))
                and (len(V)==3 or len({w[a] for a in V})<=3)):
                good|=1<<i
        return good
    @lru_cache(None)
    def rec(i,j):
        if j==i+1: return (full,)
        S=set()
        for m in range(1,1<<(j-i-1)):
            V=(i,)+tuple(x for x in range(i+1,j) if m>>(x-i-1)&1)+(j,)
            acc={cell(V)}
            for a,b in zip(V,V[1:]):
                acc={p&q for p in acc for q in rec(a,b)}
            S.update(acc)
        return tuple(sorted(S,key=int.bit_count))
    A=[]
    for s in rec(0,k-1):
        assert s
        if not any(a&s==a for a in A): A.append(s)
    return A

def permute(a,perm):
    out=0
    while a:
        x=a&-a; out|=perm[x.bit_length()-1]; a-=x
    return out

def run(k):
    st=time.monotonic()
    W=words(k); ix={w:i for i,w in enumerate(W)}
    def canon(w):
        p={}; return tuple(p.setdefault(c,len(p)) for c in w)
    rp=[1<<ix[canon(w[::-1])] for w in W]; tp=[1<<(k-1-i) for i in range(k)]
    @lru_cache(None)
    def rev(w): return permute(w,rp)
    A=catalog(k)
    @lru_cache(None)
    def certified(w): return any(a&w==a for a in A)
    groups=[{},{}]
    counts=Counter()
    for n in range(10,15):
        for steps in combinations(range(n-2),k-1):
            F=zipper(k,n,set(steps))
            R,ds,adj=shore(k,n,F)
            counts.update({"shores":1,"adj3":adj,"all_markings":1<<len(F),
                           "saturated":ds,"frontier":len(R)})
            for w,t,m in R:
                cert=certified(w)
                counts["no_aux"]+=not cert
                for flag,g in enumerate(groups):
                    b,u=(rev(w),permute(t,tp)) if flag else (w,t)
                    key=n,b,u,cert
                    if key not in g: g[key]=[1,(n,steps,m)]
                    else: g[key][0]+=1
    print("k",k,"shore audit",dict(counts),"minimal_aux_disks",len(A),
          "group count",len(groups[0]),"shore seconds",round(time.monotonic()-st,2),flush=True)
    full=(1<<k)-1
    # Both orientations, including self-pairs; grouping preserves multiplicities.
    tested=singles=uncert=0; best=None; best_unc=None
    for flag,g in enumerate(groups):
        for (n,w,t,c),(z,id1) in groups[0].items():
            for (N,b,u,d),(Z,id2) in g.items():
                if n+N-k<=14 or t|u!=full: continue
                x=w&b; s=x.bit_count(); tested+=z*Z
                if s==1: singles+=z*Z
                if not (c and d): uncert+=z*Z
                if best is None or s<best[0]: best=(s,id1,id2,flag)
                if not (c and d) and (best_unc is None or s<best_unc[0]):
                    best_unc=(s,id1,id2,flag)
                if not s:
                    print("HIT",k,best,flush=True)
                    return True
    print("k",k,"eligible ordered frontier pairs",tested,"singletons",singles,
          "pairs lacking two auxiliary certificates",uncert,"best",best,
          "best lacking two certificates",best_unc,"seconds",round(time.monotonic()-st,2),flush=True)
    return False

for k in (6,7,8):
    if run(k): break
```
