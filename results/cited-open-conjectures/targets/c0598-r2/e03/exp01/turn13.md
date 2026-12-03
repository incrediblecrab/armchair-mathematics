```python
from itertools import combinations as C, product
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Next unrestricted maximum-degree stratum. The complete order-12
# residual calculation now requires n >= Delta+14, i.e. n >= 20 here.
# Compute a certified order ceiling for each anchored core. Tighten the
# packing by charging fold witnesses; use floating point only to suggest
# integer dual prices, and check every dual inequality exactly.
D=6
TARGET=20

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def ring(h):
    return [(1<<i)|(1<<((i+1)%h))|(1<<((i-1)%h)) for i in range(h)]

def attach(A,t):
    n=len(A)
    return [a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(1<<n)]

def has6(A):
    def dfs(v,n,m):
        return n==6 or any(dfs(w,n+1,m&~A[v]&~(1<<w)) for w in bits(m&A[v]))
    full=(1<<len(A))-1
    return any(dfs(v,1,full^(1<<v)) for v in range(len(A)))

def actions(h,opp=False):
    return [tuple((a+s*i)%h for i in range(h))
            for a in ((0,3) if opp else range(h)) for s in (-1,1)]

def maps(h,opp=False):
    return [[sum(1<<p[v] for v in bits(m)) for m in range(1<<h)]
            for p in actions(h,opp)]

def cores(h):
    base=ring(6)+[m<<6 for m in ring(h)]
    L=maps(6,True)
    R=actions(h)
    cols=[m for m in range(64) if not m&9 and m.bit_count()<=D-2
          and not has6(attach(ring(6),m))]
    seen=set()
    for word in product(cols,repeat=h):
        if not any(word) or word in seen:
            continue
        if any(sum((t>>i)&1 for t in word)>D-2 for i in (1,2,4,5)):
            continue
        seen.update(tuple(f[word[p[j]]] for j in range(h)) for f in L for p in R)
        A=base[:]
        for j,t in enumerate(word,6):
            A[j]|=t
            for i in bits(t):
                A[i]|=1<<j
        if not has6(A):
            yield "cross",word,A
    R=maps(h)
    for k,t,u in product((1,2,3),[m for m in range(1,64) if m==min(f[m] for f in L)],
                         [m for m in range(1,1<<h) if m==min(f[m] for f in R)]):
        if k==1:
            if t.bit_count()+u.bit_count()>D:
                continue
            A=attach(base,t|(u<<6))
        else:
            if 1+max(t.bit_count(),u.bit_count())>D:
                continue
            A=attach(base,t)
            for i in range(1,k):
                A=attach(A,(1<<(len(A)-1))|((u<<6) if i==k-1 else 0))
        if not has6(A):
            yield "bridge"+str(k),(t,u),A

@lru_cache(None)
def truth(n):
    full=(1<<(1<<n))-1
    return full,[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]

def options(K,cap):
    n=len(K)
    full,W=truth(n)
    allowed=full^1
    for v in range(n):
        if not cap[v]:
            allowed&=~W[v]
    P=[[] for _ in range(6)]
    def walk(v,start,m,avail,closed,k):
        P[k].append((start,m,closed))
        if k<5:
            for w in bits(avail&K[v]):
                walk(w,start,m|(1<<w),avail&~K[v]&~(1<<w),closed|K[w],k+1)
    for v in range(n):
        walk(v,v,1<<v,((1<<n)-1)^(1<<v),K[v],1)
    memo={}
    def match(yes,no):
        key=yes,no
        if key not in memo:
            z=full
            for v in bits(yes):
                z&=W[v]
            for v in bits(no):
                z&=~W[v]
            memo[key]=z
        return memo[key]
    bylen=[0]*6
    for k in range(1,6):
        for v,m,c in P[k]:
            bylen[k]|=match(1<<v,m^(1<<v))
    allowed&=~bylen[5]
    for k in (1,2):
        for u,um,uc in P[k]:
            for v,vm,vc in P[5-k]:
                if not uc&vm:
                    a=(1<<u)|(1<<v)
                    allowed&=~match(a,(um|vm)^a)
    out=[]
    for t in bits(allowed):
        j=t.bit_count()
        if j<=D:
            ell=1+max(k for k in range(1,5) if bylen[k]>>t&1)
            w=1+(D-j)*sum((D-1)**i for i in range(5-ell))
            out.append((t,w))
    return out

def dual(cap,fold,T):
    n=len(cap)
    # Row t expresses sum of capacity prices minus prices of the
    # folds it witnesses >= its BFS subtree weight.
    rows=[tuple(bits(t))+tuple(n+i for i,(u,v) in enumerate(fold)
                               if t>>u&1 and not(t>>v&1)) for t,w in T]
    if not rows:
        return n
    M=np.zeros((len(T),n+len(fold)),dtype=np.int32)
    for i,inds in enumerate(rows):
        for j in inds:
            M[i,j]=1 if j<n else -1
    ws=[w for t,w in T]
    opt=linprog(cap+[-1]*len(fold),A_ub=-M,b_ub=-np.array(ws),
                bounds=[(0,None)]*n+[(0,128)]*len(fold),method="highs")
    assert opt.success, opt.message
    scale=10**6
    p=[max(0,int(round(x*scale))) for x in opt.x]
    def price(js):
        return sum(p[j] if j<n else -p[j] for j in js)
    # Every type has a nonempty core neighborhood; increasing each
    # capacity price by the maximum deficit repairs every constraint.
    delta=max(0,max(scale*w-price(js) for js,w in zip(rows,ws)))
    for i in range(n):
        p[i]+=delta
    assert all(price(js)>=scale*w for js,w in zip(rows,ws))
    return n+(sum(x*y for x,y in zip(cap,p))-sum(p[n:]))//scale

def pack(cap,fold,T,ceiling,end):
    n=len(cap)
    top=0
    base=[]
    Z=[]
    for t,w in T:
        m=min(cap[u] for u in bits(t))
        ls=list(range(top+1,top+m+1))
        top+=m
        base.extend([-b,a] for a,b in zip(ls,ls[1:]))
        Z.append(ls)
    for u,c in enumerate(cap):
        ls=[x for (t,w),z in zip(T,Z) if t>>u&1 for x in z]
        if len(ls)>c:
            enc=CardEnc.atmost(lits=ls,bound=c,encoding=EncType.seqcounter,top_id=top)
            top=max(top,enc.nv)
            base.extend(enc.clauses)
    for u,v in fold:
        base.append([z[0] for (t,w),z in zip(T,Z) if t>>u&1 and not(t>>v&1)])
    weights=[]
    for (t,w),z in zip(T,Z):
        for x in z:
            weights.append(x)
            for _ in range(1,min(w,ceiling-n)):
                top+=1
                base.append([-top,x])
                weights.append(top)
    def feasible(k):
        if k>len(weights):
            return False
        with Minisat22(bootstrap_with=base) as s:
            if k>0:
                enc=CardEnc.atleast(lits=weights,bound=k,top_id=top,
                                    encoding=EncType.seqcounter)
                s.append_formula(enc.clauses)
            while monotonic()<end:
                s.conf_budget(300)
                ans=s.solve_limited()
                if ans is not None:
                    return ans
        return None
    ans=feasible(TARGET-n)
    if ans is False:
        return TARGET-1,True
    if ans is None:
        return ceiling,False
    lo,hi=TARGET,ceiling
    while lo<hi:
        mid=(lo+hi+1)//2
        ans=feasible(mid-n)
        if ans is None:
            return hi,False
        if ans:
            lo=mid
        else:
            hi=mid-1
    return lo,True

def main():
    start=monotonic()
    work=[]
    for h in (4,5,6):
        hist=Counter()
        ub=Counter()
        for kind,word,A in cores(h):
            n=len(A)
            cap=[D+1-a.bit_count() for a in A]
            assert min(cap)>=0
            folds=[(u,v) for u in range(n) for v in range(n) if u!=v
                   and not(A[u]&~(1<<u)&~A[v])]
            if any(not cap[u] for u,v in folds):
                hist['saturated fold']+=1
                continue
            T=options(A,cap)
            if any(not any(t>>u&1 and not(t>>v&1) for t,w in T) for u,v in folds):
                hist['inseparable fold']+=1
                continue
            b=dual(cap,folds,T)
            if b<TARGET:
                hist['dual excludes']+=1
            else:
                hist['needs packing']+=1
                ub[b]+=1
                work.append((h,kind,word,cap,folds,T,b))
        print("degree 6, missed hole",h,"all cores",dict(hist),
              "remaining rigorous order ceilings",dict(sorted(ub.items())),
              "elapsed",round(monotonic()-start,1),flush=True)
    stats=Counter()
    byh=Counter()
    allceil=Counter()
    highest=[]
    for h,kind,word,cap,folds,T,b in sorted(work,key=lambda z:z[-1]):
        if monotonic()-start<225:
            k,exact=pack(cap,folds,T,b,min(start+230,monotonic()+1.0))
        else:
            k,exact=b,False
        stats['excluded' if k<TARGET else 'exact surviving ceiling' if exact else 'upper only']+=1
        if k>=TARGET:
            byh[h]+=1
            allceil[k]+=1
            highest.append((k,h,kind,word,exact))
    print("degree 6 packing",dict(stats),"surviving by hole",dict(byh),
          "order ceilings",dict(sorted(allceil.items())),"largest",sorted(highest,reverse=True)[:6],
          "elapsed",round(monotonic()-start,1),flush=True)

main()
```
