```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np
import time

start=time.monotonic()
def pts(m):
    return [i for i in range(m.bit_length()) if m>>i&1]
@lru_cache(None)
def lines(n,T):
    pairs={(1<<i)|(1<<j) for i in range(n) for j in range(i)}
    for m in T:
        for i,j in combinations(pts(m),2):
            pairs.remove((1<<i)|(1<<j))
    return tuple(sorted(pairs.union(T)))
def packs(L,k=0,used=0):
    yield ()
    for i in range(k,len(L)):
        if not used&L[i]:
            for h in packs(L,i+1,used|L[i]):
                yield (L[i],)+h

# Permutations within invariant color classes, in canonical class order.
@lru_cache(None)
def table(sizes):
    n=sum(sizes)
    groups=[]
    off=0
    for s in sizes:
        groups.append(tuple(permutations(range(off,off+s))))
        off+=s
    a=np.asarray([sum(p,()) for p in product(*groups)],dtype=np.uint16)
    z=np.zeros((len(a),1<<n),dtype=np.uint8)
    for j in range(n):
        z[:,1<<j:2<<j]=z[:,:1<<j]|((1<<a[:,j:j+1]).astype(np.uint8))
    return z
def maps(n,T):
    c=(0,)*n
    while True:
        sig=[(c[i],tuple(sorted(tuple(sorted(c[j] for j in pts(m))) for m in T if m>>i&1))) for i in range(n)]
        ids={v:j for j,v in enumerate(sorted(set(sig)))}
        d=tuple(ids[v] for v in sig)
        if c==d:break
        c=d
    order=sorted(range(n),key=lambda j:c[j])
    p=[order.index(i) for i in range(n)]
    def f(m):return sum(1<<p[i] for i in pts(m))
    def inv(m):return sum(1<<order[i] for i in pts(m))
    return f,inv,table(tuple(Counter(c)[i] for i in range(max(c)+1)))
def canon(n,T):
    if not T:return ()
    f,inv,z=maps(n,T)
    a=np.sort(z[:,[f(m) for m in T]],axis=1)
    for i in range(len(T)):
        if len(a)==1:break
        col=a[:,i]
        a=a[col==col.min()]
    return tuple(map(int,a[0]))
def orbitpacks(n,T):
    f,inv,z=maps(n,T)
    target=sorted(f(m) for m in T)
    if T:
        z=z[np.all(np.sort(z[:,target],axis=1)==target,axis=1)]
    L=lines(n,T)
    seen=set()
    for H in packs(L):
        if H in seen:continue
        if H and len(z)>1:
            val=np.unique(np.sort(z[:,[f(m) for m in H]],axis=1),axis=0)
            seen.update(tuple(sorted(inv(int(m)) for m in row)) for row in val)
        yield H

types={()}
for n in range(2,8):
    nxt=set()
    for T in types:
        for H in orbitpacks(n,T):
            U=tuple(m for m in T if m not in H)+tuple(m|(1<<n) for m in H)
            nxt.add(canon(n+1,U))
    types=nxt
    print("unmarked red",n+1,len(types),round(time.monotonic()-start,1),flush=True)

# For |S|=11 each secant labels one blue. At blue m every other blue n
# must be assigned a row q in {p} U (R \ (m U n)); at red q the
# classes of that row can use only blues not on a secant through q.
# Count the precise domains for this forced one-owner case.
count=Counter(); eq=Counter(); qstats=Counter(); sample={}
for T in sorted(types):
    L=lines(8,T)
    for H in orbitpacks(8,T):
        S=tuple(m for m in L if m not in H)
        g=tuple(sorted([m.bit_count() for m in H]+[1]*(8-sum(m.bit_count() for m in H)),reverse=True))
        count[len(S)]+=1
        if len(S)!=11:continue
        key=(g,tuple(sorted(Counter(m.bit_count() for m in S).items())))
        eq[key]+=1
        forced=sum((m|n)==255 for m,n in combinations(S,2))
        qstats[forced]+=1
        sample.setdefault(key,(T,H))
print("all marked abstract types by |S|",sorted(count.items()))
print("free-anchor types",sum(eq.values()),"buckets",len(eq),"forced p-pairs",sorted(qstats.items()))
for k,v in sorted(eq.items()):
    print(k,v,"representative large red lines / p-secants (bitmasks)",sample[k])
print("seconds",round(time.monotonic()-start,1))
```
