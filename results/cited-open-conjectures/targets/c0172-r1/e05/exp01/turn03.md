```python
from collections import Counter, defaultdict
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

# Runs do not share files. Reconstruct the maps in this run.
def tri(a,b,c):
    return min((a,b,c),(b,c,a),(c,a,b))

def links(F):
    S=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        S[a][b]=c; S[b][c]=a; S[c][a]=b
    R=[]
    for s in S:
        a=min(s); r=[a]
        while s[r[-1]]!=a: r.append(s[r[-1]])
        assert len(r)==len(s)
        R.append(tuple(r))
    return R

def rooted(R,v):
    def code(w,sign):
        order=[v]; parents=[w]; num={v:0}; out=bytearray()
        for i,u in enumerate(order):
            r=R[u]; j=r.index(parents[i])
            out.append(len(r))
            for k in range(len(r)):
                b=r[(j+sign*k)%len(r)]
                if b not in num:
                    num[b]=len(order); order.append(b); parents.append(u)
                out.append(num[b])
        return bytes(out)
    d=min(len(R[w]) for w in R[v])
    return min(code(w,s) for w in R[v] if len(R[w])==d for s in (1,-1))

def canon(R):
    inv=[(len(r),tuple(sorted(len(R[w]) for w in r))) for r in R]
    m=min(inv)
    return min(rooted(R,v) for v in range(len(R)) if inv[v]==m)

def expand(L):
    ans={}
    for F in L:
        R=links(F); x=len(R)
        for v,r in enumerate(R):
            d=len(r)
            for t in range(1,(d-2)//2+1):
                for i in range(d if 2*t+2!=d else d//2):
                    q=tuple(r[(i+j)%d] for j in range(t+2))
                    H=(F-{tri(v,a,b) for a,b in zip(q,q[1:])}) | {
                        tri(x,a,b) for a,b in zip(q,q[1:])} | {
                        tri(v,q[0],x),tri(v,x,q[-1])}
                    k=canon(links(H))
                    if k not in ans: ans[k]=H
    return list(ans.values())

def disks(L):
    for F in L:
        R=links(F); seen=set()
        for v,r in enumerate(R):
            k=rooted(R,v)
            if k in seen: continue
            seen.add(k)
            ren={a:i for i,a in enumerate((*r,*(u for u in range(len(R)) if u!=v and u not in r)))}
            faces=tuple(sorted(tri(*(ren[a] for a in f)) for f in F if v not in f))
            N=[set() for _ in ren]
            for a,b,c in faces:
                N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
            yield len(r),faces,N

def var(v,c): return 4*v+c+1

def clauses(N):
    C=[]
    for v,A in enumerate(N):
        C.append([var(v,c) for c in range(4)])
        C.extend([-var(v,a),-var(v,b)] for a,b in combinations(range(4),2))
        d=min(3,len(A))
        if d:
            for outside in combinations(range(4),5-d):
                C.append([var(u,c) for u in A for c in outside])
    return C

def witness(s,N,p,pat):
    if not s.solve(assumptions=[var(v,c) for v,c in zip(p,pat)]): return None
    m=set(s.get_model())
    col=[next(c for c in range(4) if var(v,c) in m) for v in range(len(N))]
    masks=[sum(1<<c for c in {col[u] for u in A}) for A in N]
    assert all(mask.bit_count()>=min(3,len(A)) for mask,A in zip(masks,N))
    assert tuple(col[v] for v in p)==pat
    return tuple(masks[v] for v in p)

start=monotonic()
L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
D=Counter(); hist=defaultdict(Counter)
for n,expected in enumerate((1,1,2,4,10,25,87,313),6):
    if n>6: L=expand(L)
    assert len(L)==expected,(n,len(L))
    for h,F,N in disks(L):
        D[n,h]+=1
        assert len(F)==2*n-4-h and min(map(len,N))>=3
        with Solver(name='g3',bootstrap_with=clauses(N)) as s:
            for k in range(3,min(7,h-1)+1):
                pats=list(dict.fromkeys(tuple(j%a for j in range(k)) for a in (3,4,2)))
                for i in range(h):
                    p=tuple((i+j)%h for j in range(k))
                    assert all(p[b] not in N[p[a]] for a in range(k) for b in range(a+2,k))
                    # These are genuine profile rows, with every path demand
                    # already satisfied by this one side. A common pattern
                    # certifies a pair in both orientations, since reversal of
                    # each periodic pattern is a permutation of its colors.
                    hits=sum(1<<j for j,pat in enumerate(pats) if witness(s,N,p,pat) is not None)
                    hist[n,h,k][hits]+=1
    print("sphere order",n,"pointed disks by rim",
          {h:D[n,h] for h in range(4,n) if D[n,h]},"elapsed",round(monotonic()-start,1),flush=True)

print("Searching rectangular order/rim ranges for the reported corpus fingerprints:")
for a in range(6,14):
    for b in range(a,14):
        for lo in range(4,13):
            for hi in range(lo,13):
                area=[(n,h,c) for (n,h),c in D.items() if a<=n<=b and lo<=h<=hi]
                count=sum(c for n,h,c in area)
                masks=sum(c*2**(2*n-4-h) for n,h,c in area)
                if count==823 or masks==103750128:
                    print("match",a,b,lo,hi,count,masks)

for k in range(3,8):
    H=Counter()
    for (n,h,kk),rows in hist.items():
        if kk==k: H.update(rows)
    # Unordered port pairs with repetition, before distinguishing the two gluings.
    total=sum(H.values())*(sum(H.values())+1)//2
    unresolved=sum(H[a]*H[b] for a in H for b in H if a<b and not a&b)+H[0]*(H[0]+1)//2
    print("path vertices",k,"port hit-mask histogram",dict(sorted(H.items())),
          "pairings including both orientations",2*total,
          "certified",2*(total-unresolved),"remaining",2*unresolved)
```
