```python
from math import comb
from functools import cache
from itertools import product
from collections import deque
from time import monotonic

P = 2470802868028531
start = monotonic()

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def layer(r, d):
    x = max(21, r-10)-d
    return 30-x, r-x  # left omissions and right inclusions

@cache
def classes(n,s):
    w = {m:C(n,s-m)-C(n,s-m-1) for m in range(max(0,2*s-n),s+1)}
    assert sum(w.values()) == C(n,s)
    return w

@cache
def upper(n,s,m):
    return tuple(min(j,s,(j+m)//2) for j in range(n+1))

@cache
def cross(n,s,m,t,M):
    return max(a+b-k for k,(a,b) in enumerate(zip(upper(n,s,m),upper(n,t,M))))

@cache
def transitions(n,s,m):
    @cache
    def count(k,h,hit):
        if h>s or h+n-k<s or 2*h-k>m:
            return 0
        if k==n:
            return int(h==s and hit)
        return (count(k+1,h,hit or 2*h-k-1==m)
                + count(k+1,h+1,hit or 2*h-k+1==m))
    assert count(0,0,m==0)==classes(n,s)[m]
    states = {(0,m==0)}
    out = {}
    for k in range(n):
        nxt = set()
        for h,hit in states:
            uhit = hit or 2*h-k+1==m
            up = count(k+1,h+1,uhit)
            den = count(k,h,hit)
            out.setdefault((k,h),[]).append((hit,up,den))
            if up:
                nxt.add((h+1,uhit))
            if up<den:
                nxt.add((h,hit or 2*h-k-1==m))
        states = nxt
    count.cache_clear()
    return out

@cache
def forward(n,s,m,t,M,e):
    a,b = transitions(n,s,m),transitions(n,t,M)
    for (j,h),v in a.items():
        for hit,u,N in v:
            for hit2,U,D in b.get((j,h-e),()):
                if hit and not hit2 and M==m-2*e:
                    continue
                if u*D > U*N:
                    return False
    return True

@cache
def targets(n,s,m,t,e):
    def ok(M):
        if t<s-e or M<m-2*e:
            return False
        if t>=s and s-m==t-M:
            return True  # nested members of the same symmetric chain
        return (forward(n,s,m,t,M,e)
                or forward(n,n-s,m+n-2*s,n-t,M+n-2*t,e+t-s))
    return tuple(M for M in classes(n,t) if ok(M))

pw = {(X,Y):C(30,X)*C(32,Y) for X in range(21,31) for Y in range(11)}
assert sum(pw.values())==P

def run(rs,ds,budget):
    tm = monotonic()
    typ,w = [],[]
    for r,d in product(rs,ds):
        a,b = layer(r,d)
        for (m,f),(v,g) in product(classes(30,a).items(),classes(32,b).items()):
            if max(m,v)>=2*d:
                typ.append((a,b,m,v))
                w.append(f*g)

    # Complete conflicts between entire outsider types: even putting
    # both paths at their greatest possible prefix heights fails C.
    n = len(w)
    B = [0]*n
    for i,(a,b,m,v) in enumerate(typ):
        for j in range(i):
            c,f,h,k = typ[j]
            t = max(a+c-18,b+f-20)
            if t>0 and cross(30,a,m,c,h)<t and cross(32,b,v,f,k)<t:
                B[i] |= 1<<j
                B[j] |= 1<<i
    adj = [[] for _ in range(n+2)]
    src,sink=n,n+1
    to,cap=[],[]
    def edge(i,j,t):
        e=len(to)
        adj[i].append(e)
        adj[j].append(e+1)
        to.extend((j,i))
        cap.extend((t,0))
        return e
    E=[edge(src,i,w[i]) for i in range(n)]
    W=sum(w)
    prod={}
    for i,(a,b,m,v) in enumerate(typ):
        for X,Y in pw:
            # Product's actual defect counts are 30-X,Y. The target
            # paths used in the coupling are their bitwise complements.
            e=max(a+30-X-18,b+Y-20)-1
            if e<0:
                continue
            for M,V in product(targets(30,a,m,X,e),targets(32,b,v,32-Y,e)):
                key=X,Y,M,V
                j=prod.get(key)
                if j is None:
                    j=prod[key]=len(adj)
                    adj.append([])
                    edge(j,sink,classes(30,X)[M]*classes(32,32-Y)[V])
                edge(i,j,W+1)

    full=(1<<n)-1
    def bound(A):
        res=cap.copy()
        demand=W
        for i in bits(full^A):
            res[E[i]]=0
            demand-=w[i]
        while demand:
            lev=[-1]*len(adj)
            lev[src]=0
            q=deque([src])
            while q:
                i=q.popleft()
                if 0<=lev[sink]<=lev[i]:
                    continue
                for e in adj[i]:
                    j=to[e]
                    if res[e] and lev[j]<0:
                        lev[j]=lev[i]+1
                        q.append(j)
            if lev[sink]<0:
                return demand,sum(1<<i for i in bits(A) if lev[i]>=0)
            ptr=[0]*len(adj)
            def send(i,v):
                if i==sink:
                    return v
                while ptr[i]<len(adj[i]):
                    e=adj[i][ptr[i]]
                    j=to[e]
                    if res[e] and lev[j]==lev[i]+1:
                        h=send(j,min(v,res[e]))
                        if h:
                            res[e]-=h
                            res[e^1]+=h
                            return h
                    ptr[i]+=1
                return 0
            while demand and (h:=send(src,demand)):
                demand-=h
        return 0,0

    def weight(S):
        return sum(w[i] for i in bits(S))
    def common(A,T):
        for i in bits(T):
            A &= B[i]
            if not A:
                break
        return A
    def split(A,S):
        heads=sorted({B[i]&S for i in bits(S) if B[i]&S},
                     key=lambda v:(-weight(v),v))
        if not heads:
            return None
        heads=list(dict.fromkeys(heads[:10]+heads[::max(1,len(heads)//12)][:12]))
        guesses=set(heads)
        guesses.update(a&b for j,a in enumerate(heads) for b in heads[:j] if a&b)
        best=(-1,-1)
        ans=None
        for y in sorted(guesses):
            x=common(A,y)
            if x&S:
                y=common(A,x)
                h,k=weight(x&S),weight(y&S)
                key=min(h,k),h*k
                if key>best:
                    best,ans=key,(x,y)
        return ans

    stack=[(full,W)]
    closed=[]
    calls=leaves=splits=0
    unresolved=0
    root=None
    first=None
    while stack and monotonic()-tm<budget:
        A,parent=stack.pop()
        if any(not (A&~c) for c in closed):
            continue
        ub,S=bound(A)
        calls+=1
        if root is None:
            root=ub
        if not ub:
            leaves+=1
            closed.append(A)
            continue
        if ub<=unresolved:
            continue
        side=split(A,S)
        if side is None:
            unresolved=max(unresolved,ub)
            continue
        if first is None:
            first=tuple(weight(x) for x in side)
        splits+=1
        stack.extend((A&~x,ub) for x in side)
    final=max([unresolved]+[x[1] for x in stack])
    print("ranks",rs,"misses",ds,"types",n,"potential additions",W,
          "root/final exact upper bounds",root,final,"first excluded weights",first,
          "flows/splits/zero leaves/pending",calls,splits,leaves,len(stack),
          "elapsed",round(monotonic()-tm,2),flush=True)

for rs,ds,secs in [
    ((31,),(1,2),24),((29,30),(1,2),20),((32,33),(1,2),20),
    ((30,31),(1,),20),((31,32),(1,),20),((30,31),(1,2),24),
    ((31,32),(1,2),24),((29,30,31,32,33),(1,),25),
    ((29,30,31,32,33),(1,2),35)]:
    if monotonic()-start>233:
        break
    run(rs,ds,secs)
```
