```python
from pathlib import Path
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def partitions(n, cap):
    if not n:
        yield ()
    for k in range(min(n,cap),0,-1):
        for tail in partitions(n-k,k):
            yield (k,)+tail

def crossings(pairs, cap):
    if not pairs:
        yield ()
        return
    for k in range(min(cap,pairs+1),1,-1):
        c=C(k,2)
        if c<=pairs:
            for tail in crossings(pairs-c,k):
                yield (k,)+tail

@lru_cache(None)
def profiles(n,q):
    ans=[]
    for D in partitions(n,min(n-1,q-1)):
        for F in crossings(C(n,2)-sum(C(k,2) for k in D),min(n-1,q-1)):
            if len(F)<q or sum(F)>n*(q-2):
                continue
            P=sorted(F+tuple(k for k in D if k>=2),reverse=True)
            W=sum(k-1 for k in P)
            M=sum(3-k for k in P)
            if M<3 or sum(3-k for k in F)+sum(2-k for k in D)<3:
                continue
            if len(P)>1 and P[0]+P[1]>n+1:
                continue
            if any(W < k-1+k*(n-k) for k in P):
                continue
            ans.append((D,F,W))
    return ans

def flats(r,b):
    D,F,_=r
    E,G,_=b
    d=Counter()
    for k in D: d[k,0,1]+=1
    for k in E: d[0,k,1]+=1
    for k in F: d[k,1,0]+=1
    for k in G: d[1,k,0]+=1
    d[1,1,0]+=sum(D)*sum(E)-sum(F)-sum(G)
    return d

@lru_cache(None)
def mweight(a,b,i,j,h,r,s,e):
    # Sum of (3-m) over sampled flats with m>=2. Add N per
    # pencil subfamily, whose Melchior value is 3-N instead of >=3.
    N=i+j+h
    total=0
    for u in range(max(0,i-a+r),min(i,r)+1):
        for v in range(max(0,j-b+s),min(j,s)+1):
            m=u+v+h*e
            if m>=2:
                total+=(3-m+(N if m==N else 0))*C(r,u)*C(a-r,i-u)*C(s,v)*C(b-s,j-v)
    return total

def mixed_pairs(a,b):
    for ri,r in enumerate(profiles(a,b)):
        for bi,s in enumerate(profiles(b,a)):
            if 2*(r[2]+s[2])>a*b+a+b-3:
                continue
            if sum(r[1])+sum(s[1])>a*b:
                continue
            yield ri,bi

def summed_screen(a,b,pairs):
    import numpy as np
    # Integer arrays; max entry of a sum bounded by
    # (a+b+1)^3 * 2^(a+b), well inside signed 64 bits here.
    pairs=list(pairs)
    if not pairs: return []
    flatrows=[flats(profiles(a,b)[i],profiles(b,a)[j]) for i,j in pairs]
    types=sorted(set().union(*(set(row) for row in flatrows)))
    rows=np.array([[row[t] for t in types] for row in flatrows],dtype=np.int64)
    keep=np.arange(len(pairs))
    subs=sorted(((i,j,h) for i in range(a+1) for j in range(b+1) for h in (0,1) if i+j+h>=3),
                key=lambda u:-sum(u))
    for i,j,h in subs:
        weights=np.array([mweight(a,b,i,j,h,*t) for t in types],dtype=np.int64)
        keep=keep[(rows[keep]@weights)>=3*C(a,i)*C(b,j)]
        if len(keep)==0: break
    return [pairs[k] for k in keep]
'''
Path("rank3_eight_profiles.py").write_text(src)
exec(src)
for b in range(8,12):
    init=list(mixed_pairs(8,b))
    keep=summed_screen(8,b,init)
    print("b",b,"one-color profiles",len(profiles(8,b)),len(profiles(b,8)),
          "joint profiles (ordered colors)",len(init),"after all summed subfamily Melchior",len(keep),
          "distinct red/blue profiles",len(set(i for i,j in keep)),len(set(j for i,j in keep)),flush=True)
    Path(f"rank3_eight_pairs_{b}.txt").write_text("".join(f"{i} {j}\n" for i,j in keep))
```

