```python
from math import comb
from functools import lru_cache
from collections import Counter

def ci(*ds):
    h=(1,)
    for d in ds:
        h=tuple(sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1))
    return h
def at(p,i): return p[i] if 0<=i<len(p) else 0
def ref(p,C): return tuple(n-at(p,len(C)-1-i) for i,n in enumerate(C))
@lru_cache(None)
def mac(i,n):
    if not n: return 0
    if not i: return 4
    a=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); a+=comb(k+1,j+1)
    return a-int(i>=3)
@lru_cache(None)
def table(C):
    s=len(C)-1
    return tuple(tuple(max(y for y in range(C[i+1]+1)
                   if y<=mac(i,x) and C[i]-x<=mac(s-i-1,C[i+1]-y))
                  for x in range(n+1)) for i,n in enumerate(C[:-1]))
def inside(p,C):
    return (all(0<=x<=at(C,i) for i,x in enumerate(p)) and
            all(at(p,i+1)<=t[at(p,i)] for i,t in enumerate(table(C))))
def le(p,q):
    return all(x<=at(q,i) for i,x in enumerate(p))
def splits(h,A,B,d):
    layers=[]; good=1
    for i in reversed(range(len(h))):
        nxt=at(h,i+1); j=i-d; e=[]
        for x in range(at(A,i)+1):
            y=h[i]-x
            if not 0<=y<=at(B,j):
                e.append(0); continue
            u=table(A)[i][x] if i<len(A)-1 else 0
            v=table(B)[j][y] if 0<=j<len(B)-1 else int(j==-1)
            lo=max(0,nxt-v); hi=min(nxt,u)
            e.append(((((1<<(hi-lo+1))-1)<<lo)&good) if lo<=hi else 0)
        good=sum(1<<j for j,t in enumerate(e) if t)
        if not good: return
        layers.append(e)
    return tuple(reversed(layers))
def extreme(h,ed,B,d):
    x=h[0]; a=[]
    for e in ed:
        a.append(x); x=e[x].bit_length()-1
    return tuple(a),tuple(at(h,j+d)-at(a,j+d) for j in range(len(B)))
def paths(h,A,B,d):
    ed=splits(h,A,B,d)
    if not ed: return
    ma,mb=extreme(h,ed,B,d)
    if not le(mb,ma): return
    def dfs(a):
        i=len(a)-1; x=a[-1]
        if x<at(mb,i) or h[i]-x>at(ma,i-d): return
        if i==len(h)-1:
            yield a[:len(A)],tuple(at(h,j+d)-at(a,j+d) for j in range(len(B)))
            return
        mask=ed[i][x]
        while mask:
            z=mask & -mask; mask-=z
            yield from dfs(a+(z.bit_length()-1,))
    yield from dfs((h[0],))

E,C,L,D=ci(3,4,4,4),ci(2,3,4,4),ci(3,4,4),ci(2,2,4,4)
five=[(1,4,10,19,16,18,16)+tail+(0,0) for tail in
      [(10,6,1),(11,5,1),(11,6,0),(12,4,1),(12,5,0)]]
@lru_cache(None)
def old(p):
    e=p[1]; n=10-p[2]
    if e<4 and not inside(p,L if e==3 else ci(*([4]*e))): return False
    if n<2: return True
    if not inside(p,D):
        if n>4 or not splits(p,L,ci(*([4]*(4-n))),1): return False
    if n>=4:
        ed=splits(p,L,L,1)
        if not ed: return False
        a,b=extreme(p,ed,L,1)
        if not le(b,a): return False
    return True

def terncap(t):
    return (64,32,20,17,16,16,16)[t]

@lru_cache(None)
def irquad(p):
    n=10-at(p,2); e=at(p,1)
    if n>=4 and sum(p)>36: return False
    if e<=3:
        if sum(p)>terncap(6-at(p,2)) or not inside(p,ci(2,4,4)): return False
    return True

@lru_cache(None)
def passes(p,stage):
    if not old(p): return False
    if stage==0: return True
    if not irquad(p): return False
    if stage==1 or 10-p[2]<2: return True
    if not inside(p,D): return False
    if stage==2: return True
    return irquad(ref(p,D))

def compatible(opts):
    for i,(a,b) in enumerate(opts):
        for c,d in opts[:i+1]:
            if le(b,c) and le(d,a): return ((a,b),(c,d))

for ix,h in enumerate(five,1):
    opts=list(paths(h,C,C,2))
    print("full profile",ix,flush=True)
    for stage in range(4):
        opts=[(a,b) for a,b in opts if all(passes(p,stage)
                 for p in (a,b,ref(a,C),ref(b,C)))]
        both=compatible(opts)
        print("stage",stage,"orders",len(opts),"compatible",bool(both))
        if both and stage==3:
            print("J factors (trace,colon), both orders:",both)
            for a,b in both:
                for p in (a,b,ref(a,C),ref(b,C)):
                    print("  factor",p,"length",sum(p),"D residual",
                          ref(p,D) if 10-p[2]>=2 else None)
```
