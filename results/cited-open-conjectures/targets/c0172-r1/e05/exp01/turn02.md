```python
from pathlib import Path
import sys, pickle
from collections import Counter
work = Path("/tmp/pathglue_dxqukiov")
sys.path.insert(0,str(work))
from maps import *

def expand4(level):
    ans={}
    for F in level:
        R=links(F)
        x=len(R)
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

# The reported 38,970 is precisely the sum of the 4-connected sphere
# triangulation counts for orders 6..16. Reconstruct this corpus.
L=[frozenset(f for i in range(4) for f in (
    tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
D=[]
known=(1,1,2,4,10,25,87,313)
stats=Counter()
for n,expected in enumerate(known,6):
    if n>6: L=expand4(L)
    assert len(L)==expected,(n,len(L))
    new=disks(L)
    D.extend(new)
    for h,F in new: stats[n,h]+=1
    print(n,len(L),"distinct holes",dict(sorted(Counter(h for h,F in new).items())),flush=True)
with (work/"four.pkl").open("xb") as f: pickle.dump((L,D),f)
print("Searching for the reported counts (823 disks, 103750128 masks)")
for n in range(6,14):
    for lo in range(4,12):
        for hi in range(lo,12):
            S=[(a,b,c) for (a,b),c in stats.items() if a<=n and lo<=b<=hi]
            num=sum(c for a,b,c in S)
            masks=sum(c*2**(2*a-4-b) for a,b,c in S)
            if num==823 or masks==103750128 or .95<num/823<1.05 and .9<masks/103750128<1.1:
                print("orders through",n,"rim",lo,hi,"disks",num,"masks",masks)
print("all generated",len(D),"by path length",{k:sum(len(list(ports(h,adjacency(F),k))) for h,F in D) for k in range(3,8)})
```
