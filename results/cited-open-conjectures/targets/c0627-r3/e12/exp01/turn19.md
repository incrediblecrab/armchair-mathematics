```python
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from time import monotonic
import numpy as np

M1=[1,2,4,10,1,2,4,10,14,27,54,108,270,27,54,108,270,378]
M2=[0,3,9,1,0,3,9,4,10,243,270,324,244,243,270,324,271,325]
w=3**np.arange(6)
G=(np.arange(729)[:,None]//w%3).astype(np.int16)
add=np.stack([((G+x)%3)@w for x in G]).astype(np.int16)
neg=((-G%3)@w).astype(np.int16)
ds=np.flatnonzero(np.arange(729)<neg)
di=np.full(729,-1,int)
di[ds]=di[neg[ds]]=np.arange(len(ds))

def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def kcap(f,t):
    # A restricted t-sum layer contains a translated or reflected cap
    # of this size: use one omission, or complement the fibre first.
    return 1 if t==0 or t==f else min((f+1)//2,1+max(t,f-t))

@lru_cache(None)
def lb(ks):
    # Kneser in H. A coset of stabilizer dimension 0,1,2 contains
    # at most 1,2,4 points of a cap, respectively.
    return min(3**a*(1+sum((k-1)//u for k in ks))
               for a,u in enumerate((1,2,4,27,81,243,729)))

@lru_cache(maxsize=24000)
def capfit(key,k):
    if k<=1: return True
    D=np.unpackbits(np.frombuffer(key,dtype=np.uint8),bitorder="little")[:len(ds)].astype(bool)
    X=np.r_[ds[D],neg[ds[D]]]
    if len(X)<k-1: return False
    ok=np.zeros(729,bool); ok[X]=True
    def search(P,n,chosen):
        if n==1: return len(P)>0
        for i in range(len(P)-n+1):
            x=P[i]; T=P[i+1:]
            T=T[ok[add[neg[x],T]]]
            for z in chosen: T=T[T!=neg[add[x,z]]]
            if len(T)>=n-1 and search(T,n-1,chosen+(x,)): return True
        return False
    return search(X,k-1,(0,))

def capkey(v): return np.packbits(v,bitorder="little").tobytes()

def run(M):
    start=monotonic()
    E=np.zeros((19,729),np.int64); E[0,0]=1
    for x in M: E[1:]+=E[:-1][:,add[neg[x]]]
    assert E[18,0]==1 and E[3,0]==0
    H={h:E[h-3]==0 for h in range(3,18)}
    size={h:int(t.sum()) for h,t in H.items()}
    # A[h][s] is the bitset of offsets z with z+s in the hole layer.
    A={h:[bits(row) for row in t[add]] for h,t in H.items()}
    S1={}; S2={}
    for h in H:
        V=A[h]; B=[V[0]&V[x] for x in ds]
        S1[h]=np.array([v.bit_count() for v in B])
        if size[h]>260 or size[h]==0: continue
        S2[h]=np.array([[(b&V[y]&V[z]).bit_count() for y,z in zip(ds,add[x,ds])]
                        for x,b in zip(ds,B)],np.int16)
    print("marks",M,"hole sizes",list(size.values()),flush=True)
    stats=Counter(); rem=[]
    for f0 in range(18):
        for f1 in range((17-f0)//2+1):
            f=(f0,f1,17-f0-f1); weight=1+(f[1]!=f[2])
            split=[(sum(s),s) for s in product(*(range(v+1) for v in f))
                   if sum(s)>=3 and (s[1]-s[2])%3==0]
            def thresholds(J):
                ans={}
                for h,s in split:
                    if any(not 0<s[i]<f[i] for i in J): continue
                    ks=tuple(kcap(v-2,t-1) if i in J else kcap(v,t)
                             for i,(v,t) in enumerate(zip(f,s)))
                    ans[h]=max(ans.get(h,0),lb(ks))
                return ans
            if any(size[h]<v for h,v in thresholds(()).items()):
                stats["split cap sumset bound"]+=weight; continue
            active=[i for i in range(3) if f[i]>=3]
            dom={i:np.ones(len(ds),bool) for i in active}
            for i in active:
                for h,v in thresholds((i,)).items(): dom[i]&=S1[h]>=v
            if any(not capfit(capkey(dom[i]),(f[i]+1)//2) for i in active):
                stats["one forced swap"]+=weight; continue
            compat={}
            for i,j in combinations(active,2):
                U=np.ones((len(ds),len(ds)),bool)
                for h,v in thresholds((i,j)).items():
                    if h in S2: U &= S2[h]>=v
                compat[i,j]=U; compat[j,i]=U.T
            changed=True
            while changed:
                changed=False
                for i in active:
                    for j in active:
                        if i==j: continue
                        for z in np.flatnonzero(dom[i]):
                            if not capfit(capkey(dom[j]&compat[i,j][z]),(f[j]+1)//2):
                                dom[i][z]=False; changed=True
            if any(not capfit(capkey(dom[i]),(f[i]+1)//2) for i in active):
                stats["two-fibre swap compatibility"]+=weight; continue

            # Pin actual site differences simultaneously. Each partially
            # assigned fibre is translated independently to start at zero;
            # never assume that these translations preserve zero sums.
            # Instead intersect H_h-s over all known subset sums s: its
            # cardinality is invariant under the unknown common offset.
            finish=min(start+134,monotonic()+7.0)
            @lru_cache(None)
            def requirements(lengths):
                out={}
                for h,s in split:
                    if size[h]>260: continue
                    free=tuple(x-y for x,y in zip(f,lengths))
                    for a in product(*(range(max(0,t-v),min(t,m)+1)
                                       for t,v,m in zip(s,free,lengths))):
                        if not any(0<x<m for x,m in zip(a,lengths)): continue
                        ks=tuple(kcap(v,t-x) for v,t,x in zip(free,s,a))
                        key=(h,a); out[key]=max(out.get(key,0),lb(ks))
                return sorted(((h,a,k) for (h,a),k in out.items()),
                              key=lambda u:size[u[0]]/u[2])
            def test(P):
                lengths=tuple(map(len,P)); layer={}
                for j,F in enumerate(P):
                    L=[{0}]+[set() for _ in F]
                    for i,x in enumerate(F):
                        for t in range(i+1,0,-1):
                            L[t].update(int(add[x,y]) for y in L[t-1])
                    for t,z in enumerate(L): layer[j,t]=sorted(z)
                cache={}
                for h,a,k in requirements(lengths):
                    if a not in cache:
                        T={0}
                        for j,t in enumerate(a):
                            T={int(add[x,y]) for x in T for y in layer[j,t]}
                        cache[a]=T
                    T=cache[a]
                    if len(T)>size[h]: return False
                    R=None
                    for x in T:
                        R=A[h][x] if R is None else R&A[h][x]
                        if R.bit_count()<k: return False
                return True
            initial=tuple((0,) if v else () for v in f)
            order=[]
            for distinct in (True,False):
                todo={i:((f[i]+1)//2-1 if distinct else f[i]-(f[i]+1)//2)
                      for i in active}
                while max(todo.values(),default=0)>0:
                    for i in sorted(active,key=lambda i:int(dom[i].sum())):
                        if todo[i]>0:
                            order.append((i,distinct)); todo[i]-=1
            def walk(P,step):
                if monotonic()>finish: return 2
                if step==len(order): return 1
                i,unique=order[step]; V=P[i]; k=(f[i]+1)//2
                allowed=dom[i].copy()
                for j in active:
                    if j==i: continue
                    for x,y in combinations(P[j],2):
                        if x!=y: allowed&=compat[j,i][di[add[x,neg[y]]]]
                allowed_sites=np.zeros(729,bool)
                allowed_sites[ds[allowed]]=allowed_sites[neg[ds[allowed]]]=True
                allowed_sites[0]=not unique
                cand=allowed_sites.copy()
                for x in V: cand&=allowed_sites[add[neg[x]]]
                for x,y in combinations(V,2): cand[neg[add[x,y]]]=False
                lo=V[-1]+1 if unique else (V[-1] if len(V)>k else 0)
                for z in np.flatnonzero(cand[lo:])+lo:
                    if monotonic()>finish: return 2
                    W=P[:i]+(V+(int(z),),)+P[i+1:]
                    if test(W):
                        result=walk(W,step+1)
                        if result: return result
                return 0
            status=walk(initial,0)
            if status==0: stats["pinned fibre subset layers"]+=weight
            else:
                stats[("","necessary tests survive","DFS budget")[status]]+=weight
                rem.append((f,status,[int(dom[i].sum()) for i in active]))
    print("exact quotient exclusions (all 171 labelled profiles)",dict(stats),
          "remaining up to swapping quotient signs (1=passes,2=unfinished)",rem,
          flush=True)

for m in (M1,M2): run(m)
```
