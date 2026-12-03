```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic

# Independent verifier: enumerate actual (s+2)-sets and branch on their
# required host edges. No SAT solver and no files from previous runs.
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def partitions(n, k, lo=1):
    if not k:
        if not n:
            yield ()
        return
    for v in range(lo, n//k + 1):
        for p in partitions(n-v, k-1, v):
            yield (v,) + p

def profiles(d):
    if d == 10:
        for q in range(7):
            yield "star4", 5, tuple((0,v) for v in range(1,5)), (1,)*q + (0,)*(10-q)
        for q in range(5,11):
            for w in range(5,q+1):
                for p in partitions(q,w):
                    yield "empty",w,(),tuple(1<<j for j,f in enumerate(p) for _ in range(f)) + (0,)*(10-q)
        return
    # h=0,1 are impossible since q+2h>=22 and q<=18.
    # For a star with h>=3: q<=18-h, at least q-9 rows hit the center.
    # Repairing a center-leaf edge needs h-1 vertices of A; repairing
    # a center-row edge requires h-1 core neighbors of that row.
    for h in range(3,10):
        for q in range(19-h):
            b = q+h-11
            assert not (q<=2*b and comb(h-1,2)<=b and q+max(0,q-9)*(h-3)<=2*b)
    for z in range(3,10):
        for a,b,c in product(range(10),repeat=3):
            if b>c or a+b+c>9:
                continue
            for p in partitions(9-a-b-c,z):
                r=(6,)*a+(3,)*b+(5,)*c+tuple(1|(1<<j) for j,f in enumerate(p,3) for _ in range(f))
                yield "star2",3+z,((0,1),(0,2)),r
    for e in (0,1):
        for f,g,h in product(range(10),repeat=3):
            if f>g or e+g+h>9 or (w:=2+f+g+h)<6:
                continue
            E=tuple(([(0,1)] if e else [])+[(0,j) for j in range(2,2+f)]
                    +[(1,j) for j in range(2+f,2+f+g)]
                    +[(i,j) for j in range(2+f+g,w) for i in (0,1)])
            N=[0]*w
            for i,j in E:
                N[i]|=1<<j
                N[j]|=1<<i
            if min(N)==0 or max(z.bit_count() for z in N)==len(E):
                continue
            cov=[(i,j) for i,j in combinations(range(w),2) if all(i in uv or j in uv for uv in E)]
            def signature(uv):
                i,j=uv
                mask=~((1<<i)|(1<<j))
                a,b=N[i]&mask,N[j]&mask
                return (int(bool(N[i]&(1<<j))),*sorted(((a&~b).bit_count(),(b&~a).bit_count())),(a&b).bit_count())
            if (e,f,g,h)!=min(map(signature,cov)):
                continue
            opt=sorted({0,*((1<<i)|(1<<j) for i,j in cov),*(1<<v for uv in cov for v in uv)})
            for r in combinations_with_replacement(opt,9):
                if sum(z.bit_count() for z in r)+2*len(E)>=22:
                    yield "cover2",w,E,r

@lru_cache(None)
def walpha(w,E):
    N=[0]*w
    for i,j in E:
        N[i]|=1<<j
        N[j]|=1<<i
    @lru_cache(None)
    def alpha(T):
        for i,j in E:
            if (T>>i)&(T>>j)&1:
                return max(alpha(T^(1<<i)),alpha(T^(1<<j)))
        return T.bit_count()
    return N,alpha

def scalar(d,w,E,r):
    s=w+d-11
    full=(1<<w)-1
    N,alpha=walpha(w,E)
    low=[a.bit_count() for a in r]
    cap=comb(d+1,2)+sum(low)+len(E)-56
    wd=[sum(a>>v&1 for a in r) for v in range(w)]
    if sum(low)>2*cap or any(not 1<=wd[v]+N[v].bit_count()<=d for v in range(w)):
        return
    for a,row in enumerate(r):
        for j in bits(row):
            k=max(0,s-alpha(full&~(row|N[j])))
            if comb(k+1,2)>cap or k>d-wd[j]:
                return
            low[a]=max(low[a],k)
    if sum(low)>2*cap:
        return
    for i,j in E:
        k=max(0,s-alpha(full&~(N[i]|N[j]))))
        if k>=2 and (comb(k,2)>cap or k>sum(not (a&((1<<i)|(1<<j))) for a in r)):
            return
    return cap,low

def direct(d,w,E,r,cap,low):
    s=w+d-11
    pair=list(combinations(range(d),2))
    edge={uv:1<<z for z,uv in enumerate(pair)}
    inc=[sum(b for uv,b in edge.items() if a in uv) for a in range(d)]
    x=d+w
    rr=[row|(1<<w) for row in r]  # outside indices 0..w-1=W, w=x
    demand={uv:{b} for uv,b in edge.items()}
    for a,row in enumerate(rr):
        for j in bits(row):
            demand[a,d+j]=set()
    for i,j in E:
        demand[d+i,d+j]=set()
    outside=[[] for _ in range(w+2)]
    for T in range(1<<(w+1)):
        miss=[(d+i,d+j) for i,j in E if (T>>i)&(T>>j)&1]
        if len(miss)<=1:
            outside[T.bit_count()].append((T,miss[0] if miss else None))
    # Every (s+2)-set is uniquely U union T. If it has two fixed
    # missing fringe edges it cannot witness any single repair.
    for p in range(d+1):
        f=s+2-p
        if not 0<=f<=w+1 or comb(p,2)>cap+1:
            continue
        for U in combinations(range(d),p):
            M=sum(edge[uv] for uv in combinations(U,2))
            one=two=0
            for a in U:
                two|=one&rr[a]
                one|=rr[a]
            clean=False
            for T,miss in outside[f]:
                if T&two:
                    continue
                cross=T&one
                if cross:
                    if miss is not None or cross&(cross-1):
                        continue
                    a=next(a for a in U if rr[a]&cross)
                    miss=(a,d+cross.bit_length()-1)
                if miss is None:
                    clean=True
                elif comb(p,2)<=cap:
                    demand[miss].add(M)
            if clean:
                for uv in combinations(U,2):
                    demand[uv].add(M^edge[uv])

    @lru_cache(maxsize=50000)
    def affordable(M):
        left=cap-M.bit_count()
        if left<0:
            return False
        deficit=[max(0,k-(M&m).bit_count()) for k,m in zip(low,inc)]
        return max(deficit)<=left and sum(deficit)<=2*left

    opts=[]
    for opts0 in demand.values():
        if 0 in opts0:
            continue
        minimal=[]
        for m in sorted(opts0,key=lambda m:(m.bit_count(),m)):
            if affordable(m) and not any((k&m)==k for k in minimal):
                minimal.append(m)
        if not minimal:
            return "impossible pair",0,None
        opts.append(minimal)
    opts.sort(key=len)
    nodes=0
    @lru_cache(None)
    def dfs(M):
        nonlocal nodes
        nodes+=1
        best=None
        for O in opts:
            if any((m&M)==m for m in O):
                continue
            B={m|M for m in O if affordable(m|M)}
            if not B:
                return
            if best is None or len(B)<len(best):
                best=B
                if len(B)==1:
                    break
        if best is None:
            for k,incident in zip(low,inc):
                if (M&incident).bit_count()<k:
                    best={M|(1<<i) for i in bits(incident&~M) if affordable(M|(1<<i))}
                    break
            else:
                return M
        for new in sorted(best):
            ans=dfs(new)
            if ans is not None:
                return ans
    ans=dfs(0)
    return ("incompatible pairs" if ans is None else "clique survivor"),nodes,ans

start=monotonic()
for d in (10,9):
    raw=Counter()
    scalarpass=Counter()
    result=Counter()
    nodes=Counter()
    for label,w,E,r in profiles(d):
        raw[label]+=1
        v=scalar(d,w,E,r)
        if v is None:
            continue
        scalarpass[label,w]+=1
        reason,k,M=direct(d,w,E,r,*v)
        result[label,reason]+=1
        nodes[label]+=k
        if M is not None:
            print("RECHECK",d,w,E,r,"host core",
                  [uv for i,uv in enumerate(combinations(range(d),2)) if M>>i&1],flush=True)
            raise SystemExit
    print("d",d,"raw",dict(raw),"scalar",dict(scalarpass),"direct",dict(result),
          "branch states",dict(nodes),"seconds",round(monotonic()-start,2),flush=True)
```
