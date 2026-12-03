```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def part(n,m):
    if not n:
        yield ()
    for k in range(min(n,m),0,-1):
        for t in part(n-k,k):
            yield (k,)+t

@lru_cache(None)
def lines(n,m):
    if not n: return ((),)
    if m<2: return ()
    v=C(m,2)
    return lines(n,m-1)+tuple((m,)+t for t in lines(n-v,m) if n>=v) if n>=v else lines(n,m-1)

def prof(n,other):
    out=[]
    for g in part(n,n):
        for s in lines(C(n,2)-sum(C(k,2) for k in g),min(len(g),n)):
            if len(s)<other or sum(s)>n*(other-2): continue
            if any(sum(max(0,k-j) for k in s) >
                   (other-2)*sum(g[j:]) for j in range(1,len(g))): continue
            out.append((g,s))
    return out

R=prof(8,11); B=prof(11,8)
# Score each line's contribution to Melchior and Hirzebruch, after
# drawing x red and y blue points without replacement and retaining p=e.
def M(k): return 3-k if k>=2 else 0
def H(k): return 4 if k==2 else 3 if k==3 else -4*max(k-4,0)
@lru_cache(None)
def weight(r,b,p,x,y,e):
    a=h=0
    for i in range(min(r,x)+1):
        ir=C(r,i)*C(8-r,x-i)
        for j in range(min(b,y)+1):
            n=i+j+p*e
            v=ir*C(b,j)*C(11-b,y-j)
            a+=v*M(n); h+=v*H(n)
    return a,h

def summary(g,s): return tuple(sorted(Counter(g).items())),tuple(sorted(Counter(s).items()))
def add(q,i,j,k,v):
    if v:q[i,j,k]=q.get((i,j,k),0)+v

def local(n,g,s):
    # Local budget at each point before assigning individual opposite owners.
    sizes=tuple(sorted(set(s)))
    @lru_cache(None)
    def f(left,j,slots):
        if not left: return True
        if not slots or j==len(sizes): return False
        t=sizes[j]
        return any(f(left-h*(t-1),j+1,slots-h)
                   for h in range(min(left//(t-1),s.count(t),slots)+1))
    return all(f(n-v,0,(11 if n==8 else 8)-2) for v in set(g))
R=[(g,s) for g,s in R if local(8,g,s)]
B=[(g,s) for g,s in B if local(11,g,s)]
print("individual profiles",len(R),len(B),flush=True)

# Vectorize the initial exact integer screens across all blue profiles.
import numpy as np
def scores(g,s):
    return [sum(map(f,(k+1 for k in g+s))) for f in (M,H)]
bm,bh=np.array([scores(g,s) for g,s in B],dtype=np.int64).T
bs=np.array([sum(s) for g,s in B])
bp=np.array([max(g) for g,s in B])
pre=[]
for g,s in R:
    a,h=scores(g,s)
    d=88-sum(s)-bs
    for j in np.flatnonzero((d>=0)&(a+bm+d>=3)&(h+bh+4*d>=80)&((max(g)>1)|(bp>1))):
        G,D=B[j]
        pre.append((g,s,G,D))
print("whole arrangement screens",len(pre),flush=True)

samples=sorted(((x,y,e) for x in range(1,9) for y in range(1,12) for e in (0,1)
                if (e or min(x,y)>=2) and x+y+e>=4),
               key=lambda z:-(z[0]+z[1]+z[2]))
@lru_cache(None)
def side(g,s,red,x,y,e):
    a=h=mx=0
    for fam,own in ((g,1),(s,0)):
        for t,k in Counter(fam).items():
            r,b=(t,1-own) if red else (1-own,t)
            ma,hi=weight(r,b,own,x,y,e)
            a+=k*ma; h+=k*hi
            mx=max(mx,min(r,x)+min(b,y)+own*e)
    return a,h,mx
live=pre
for x,y,e in samples:
    n=x+y+e; den=C(8,x)*C(11,y)
    ma,hi=weight(1,1,0,x,y,e)
    nex=[]
    for g,s,G,D in live:
        a,h,m=side(g,s,True,x,y,e); b,z,v=side(G,D,False,x,y,e)
        d=88-sum(s)-sum(D)
        if a+b+ma*d<3*den: continue
        if max(m,v,2)<=n-3 and h+z+hi*d<4*n*den: continue
        nex.append((g,s,G,D))
    live=nex
print("after exact sample screens",len(live),"red buckets",len(set((g,s) for g,s,G,D in live)),flush=True)
print("profile counts by |S|",sorted(Counter(len(s) for g,s,G,D in live).items()))
print("maximum blue multiplicities",sorted(Counter(max(max(G),max(D)) for g,s,G,D in live).items()))

# For each candidate anchor, partition the eight red points into the red
# rows through u. A nonsingleton row is precisely a secant owned by u.
# Off-p blue secants through u use DISTINCT singleton red rows.
@lru_cache(None)
def anchors(s,G,D,g):
    ans=set()
    for rows in part(8,len(g)):
        own=tuple(k for k in rows if k>=2)
        if len(own)<(2 if len(s)>11 else 1): continue
        if any(own.count(k)>s.count(k) for k in set(own)): continue
        # Existence of a zero-one red grid with these row/column sums.
        if any(sum(rows[:j])>sum(min(j,a) for a in g) for j in range(1,len(rows)+1)): continue
        for size in set(G):
            # Other blues on pu are at infinity; remaining 11-size blues
            # occur in disjoint bunches (k-1), one per singleton red row.
            if any(all(D.count(k+1)>=q.count(k) for k in set(q))
                   for q in part(11-size,max(D)-1) if len(q)<=rows.count(1)):
                ans.add((size,rows))
    return tuple(sorted(ans))

kept=[z for z in live if anchors(z[1],z[2],z[3],z[0])]
print("anchor-profile survivors",len(kept),"by |S|",sorted(Counter(len(z[1]) for z in kept).items()))
print("red buckets",len(set((g,s) for g,s,G,D in kept)))
for n in sorted(set(len(z[1]) for z in kept)):
    q=[z for z in kept if len(z[1])==n]
    print("S",n,"possible anchor rows",sorted(set(rows for g,s,G,D in q for k,rows in anchors(s,G,D,g))))
```
