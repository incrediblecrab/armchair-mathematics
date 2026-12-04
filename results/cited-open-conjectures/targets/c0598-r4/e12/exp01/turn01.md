```python
from itertools import combinations
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    i=len(A)
    return tuple(a | (((m>>j)&1)<<i) for j,a in enumerate(A))+(m,)

def paths6(A):
    def dfs(path,available):
        if len(path)==6:
            if path[0]<path[-1]:
                yield tuple(path)
            return
        u=path[-1]
        for w in bits(A[u]&available):
            yield from dfs(path+[w],available & ~A[u] & ~(1<<w))
    for u in range(len(A)):
        yield from dfs([u],((1<<len(A))-1)^(1<<u))

def free(A):
    return next(paths6(A),None) is None

cycle=tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
# 0=y,1=x,2=p,3=r,4=s,5=t,6=v.
# v sees both gateways and misses p,r. Classify both possible exterior replies.
for a in (0,1):
    for b in (0,1):
        m=3+16*a+32*b
        A=add(cycle,m)
        if not free(A):
            print("v-mask",m,"forbidden path",next(paths6(A)))
            continue
        masks=[z for z in range(128) if free(add(A,z))]
        # Candidate additional original exclusives in H and touching r.
        # This is only a single-vertex necessary test; do not identify
        # vertices outside N[v] with vertices of H without checking reachability.
        groups=Counter((z&3,bool(z&8)) for z in masks if not z&64 and z&3 in (1,2))
        print("v-mask",m,"s,t exterior",(a,b),"extensions",len(masks),
              "possible exclusive masks by (side,touches r)",sorted(groups.items()))
        print("opposite touching masks",[z for z in masks if z&75==9])
```
