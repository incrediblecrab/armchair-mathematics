```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from time import monotonic

start = monotonic()
ALL = (1 << 64) - 1
LOW = [sum(1 << x for x in range(64) if not x & (1 << j)) for j in range(6)]
def bits(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x ^= z
def shift(x,v):
    while v:
        z = v & -v
        l = LOW[z.bit_length()-1]
        x = ((x & l) << z) | ((x & (ALL ^ l)) >> z)
        v ^= z
    return x

root = ((0,), (), (), (), (), (), -1)
def equiv(A,B):
    ca,ga,ha = A[2:5]
    cb,gb,hb = B[2:5]
    opt = [[j for j,h in enumerate(hb) if h==v] for v in ha]
    order = sorted(range(len(ca)), key=lambda i:len(opt[i]))
    def rec(k,used,cells):
        if k==len(order):
            return True
        i=order[k]
        seen=set()
        for j in opt[i]:
            if used&(1<<j) or cb[j] in seen:
                continue
            seen.add(cb[j])
            nxt=[]
            for x,y in cells:
                p,q=x&ca[i],y&cb[j]
                if p.bit_count()!=q.bit_count():
                    break
                if p: nxt.append((p,q))
                if p!=x: nxt.append((p^x,q^y))
            else:
                if rec(k+1,used|(1<<j),nxt):
                    return True
        return False
    return rec(0,0,list(zip(ga,gb)))

def extend(old,a,b):
    if not old: return []
    n=a+b
    top=1<<(n-1)
    pm=(1<<a)-1
    bw=[16*(x&pm).bit_count()+(x>>a).bit_count() for x in range(top*2)]
    bad=[k//16+2*(k%16) in (4,12,20) for k in bw]
    buckets=defaultdict(list)
    def insert(W,F,C,L,base):
        groups={}
        for i,x in enumerate(W):
            k=bw[x]
            groups[k]=groups.get(k,0)|(1<<i)
        keys=sorted(groups)
        G=tuple(groups[k] for k in keys)
        H=tuple((int(i>=a),tuple((v&g).bit_count() for g in G)) for i,v in enumerate(C))
        key=(base,tuple((k,g.bit_count()) for k,g in zip(keys,G)),tuple(sorted(H)))
        o=(W,F,C,G,H,L,base)
        if not any(equiv(o,p) for p in buckets[key]):
            buckets[key].append(o)
    for W,F,C,_,__,L,base in old:
        if len(F)<6:
            insert(W,F+(n-1,),C+(0,),L+(1<<len(F),),base)
        reps=[0]
        for j in F:
            reps += [x|(1<<j) for x in reps]
        h=len(W)
        full=(1<<h)-1
        for label,v in enumerate(reps):
            p=v|top
            if any(bad[x^p] for x in W):
                continue
            nc=tuple(c|((c^(full if v&(1<<i) else 0))<<h) for i,c in enumerate(C))+(full<<h,)
            insert(W+tuple(x^p for x in W),F,nc,L+(label,),base)
    return [p for bucket in buckets.values() for p in bucket]

def guaranteed_quartets(n):
    if n%4==0 and n>=20:
        return n//4-1
    return max(0,(n-8+3)//4)

# Orbits of directions under GL(6,2) preserving the fixed pair multiset.
# The extension census forgets coordinate names, so this orbit closure
# is essential before bounding each named directional matching.
@lru_cache(None)
def orbits(A):
    r=max(A).bit_length()
    N=1<<r
    freq=Counter(A)
    parent=list(range(64))
    def find(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    for imgs in permutations([x for x in freq if x],r):
        if any(freq[1<<i]!=freq[v] for i,v in enumerate(imgs)):
            continue
        g=[0]
        for v in imgs:
            if v in g: break
            g += [x^v for x in g]
        else:
            if all(freq[g[v]]==cnt for v,cnt in freq.items()):
                for v in range(N):
                    j,k=find(v),find(g[v])
                    if j!=k: parent[j]=k
    for v in range(N+1,64):
        parent[v]=N
    groups=defaultdict(int)
    for v in range(1,64):
        groups[find(v)] |= 1<<v
    return [groups.get(find(v),0) for v in range(64)]

@lru_cache(maxsize=60000)
def outside(A,C):
    dp=[1]+[0]*18
    for v,w in [(v,1) for v in A]+[(v,2) for v in C]:
        for k in range(18,w-1,-1):
            dp[k] |= shift(dp[k-w],v)
    return ALL ^ (dp[2]|dp[10]|dp[18])

def direction_mask(A,C,h,needed):
    inds0=range(len(C))
    dummy=len(C)
    orbs=orbits(A)
    got=0
    @lru_cache(None)
    def dom(i,j,d):
        ok=outside(A,tuple(sorted(v for k,v in enumerate(C) if k not in (i,j))))
        e=shift(ok,d)
        if i!=dummy: e &= shift(e,C[i]^d)
        if j!=dummy: e &= shift(e,C[j]^d)
        return e
    for split in combinations(inds0,h//2):
        inds=split+((dummy,) if h%2 else ())
        for d in bits(needed & ~got):
            if (got>>d)&1: continue
            i,j=inds[:2]
            e=dom(i,j,d)
            if not e: continue
            yes=len(inds)==2
            if not yes:
                k=inds[2]
                f,g=dom(i,k,d),dom(j,k,d)
                yes=f and g and any(f & shift(g,x) for x in bits(e))
            if yes: got |= orbs[d]
        if not (needed & ~got): break
    return got

P=[[root]]
for a in range(1,10):
    P.append(extend(P[-1],a,0))
for m in (9,8,7,6,5):
    n=42-2*m
    levels=[[o[:-1]+(i,) for i,o in enumerate(P[m])]]
    g=guaranteed_quartets(n)
    for b in range(1,n//4+1):
        levels.append(extend(levels[-1],m,b))
    bylevel=[(b,len(levels[b]),len(set(o[-1] for o in levels[b]))) for b in range(g,n//4+1)]
    print("m",m,"(quartets,kernel classes,pair-only roots) from forced to maximum",bylevel,flush=True)
    roots={o[-1] for o in levels[g]}
    # h>=11 is excluded by two outside quartets from original pairs;
    # if h=10, four outside quartets also exclude that direction.
    cap=9 if m//2+guaranteed_quartets(n-20)>=4 else 10
    usable={i:[0]+[cap]*63 for i in roots}
    for h in range(3,7):
        if monotonic()-start>235:
            print("Stopping directional tests before m,h",m,h,flush=True)
            break
        t=h//2+guaranteed_quartets(n-2*h)
        possible={i:0 for i in usable}
        relevant={i:sum(1<<d for d in range(1,64) if U[d]>=h) for i,U in usable.items()}
        for o in levels[t]:
            i=o[-1]
            if i not in usable: continue
            need=relevant[i] & ~possible[i]
            if need:
                L=o[-2]
                possible[i] |= direction_mask(L[:m],L[m:],h,need)
        for i,U in usable.items():
            for d in range(1,64):
                if not ((possible[i]>>d)&1):
                    U[d]=min(U[d],h-1)
        old=len(usable)
        usable={i:U for i,U in usable.items() if sum(U)>=comb(n,2)}
        print("  h",h,"packed quartets incl. grouped offset pairs",t,
              "root counts before/after direction capacity",old,len(usable),
              "capacity range", (min(map(sum,usable.values())),max(map(sum,usable.values()))) if usable else None,
              "required",comb(n,2),"seconds",round(monotonic()-start,1),flush=True)
        if not usable: break
    print("  capacity histograms (histogram of directional upper bounds, number of roots):",
          dict(Counter(tuple(sorted(Counter(U[1:]).items())) for U in usable.values())),flush=True)
    outside.cache_clear()
    if monotonic()-start>235: break
```
