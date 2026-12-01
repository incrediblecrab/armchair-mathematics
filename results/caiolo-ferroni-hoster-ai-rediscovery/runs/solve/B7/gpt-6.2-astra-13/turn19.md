```python
from itertools import permutations, product, combinations
from functools import cache
from collections import Counter
import time
def canon(k,L):
    groups={}
    for i in range(k):
        sig=tuple(sorted(x.bit_count() for x in L if x>>i&1))
        groups.setdefault(sig,[]).append(i)
    order=[v for _,v in sorted(groups.items())]
    if not L:return ()
    ans=None
    for blocks in product(*(permutations(v) for v in order)):
        order2=sum(blocks,());new=[0]*k
        for j,i in enumerate(order2):new[i]=1<<j
        z=tuple(sorted(sum(new[i] for i in range(k) if x>>i&1) for x in L))
        if ans is None or z<ans:ans=z
    return ans
def extend(k,fams):
    nxt=set()
    for L in fams:
        lines=list(L)+[x for i,j in combinations(range(k),2) if not any((x:=(1<<i)+(1<<j))&l==x for l in L) for x in [(1<<i)+(1<<j)]]
        def rec(at,used,chosen):
            new=tuple(l for l in L if l not in chosen)+tuple(l+(1<<k) for l in chosen)
            nxt.add(canon(k+1,new))
            for j in range(at,len(lines)):
                if not lines[j]&used:rec(j+1,used|lines[j],chosen+(lines[j],))
        rec(0,0,())
    return nxt
fams={()};ts=time.monotonic()
for k in range(8):
    fams=extend(k,fams)
    print(k+1,len(fams),"including the all-collinear configuration",round(time.monotonic()-ts,2),flush=True)
```

