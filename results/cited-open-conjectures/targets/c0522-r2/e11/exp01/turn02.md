```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb, factorial
import tempfile, os, time

code = r'''
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb, factorial

sizes = (5,7,5,7)
blocks = (tuple(range(5)),tuple(range(5,12)),tuple(range(12,17)),tuple(range(17,24)))
grp = [i for i,B in enumerate(blocks) for _ in B]
pairs = [(u,v) for v in range(24) for u in range(v)]
seed = {(u,v) for u,v in pairs if grp[u]^grp[v] != 1}
cap = [9-sizes[i^1] for i in range(4)]
Z = (0,0,0,0)

@lru_cache(None)
def profiles(i,j):
    ans = []
    for t in range(6):
        for N in product(*(range(n+1) for n in sizes)):
            if sum(N) != 12-t or N[i] < 1+(i==j) or not N[j]:
                continue
            rows = [[],[],[]]
            for a in product(*(range(n+1) for n in N)):
                s = sum(a)
                if s % 2 == 0 or s > 11-2*t:
                    continue
                q = [12-t-s-N[g^1]+a[g^1] - cap[g] for g in range(4)]
                over = [g for g in range(4) if a[g] and q[g]>0]
                allowed = not over
                special = over[0] if len(over)==1 and a[over[0]]==1 and q[over[0]]==1 else -1
                if allowed:
                    rows[2].append(a)
                if a[i] and (allowed or special==i):
                    rows[0].append(a)
                if a[j] and (allowed or special==j):
                    rows[1].append(a)
            def finish(out, rem, n, lo):
                if not n:
                    if rem == Z:
                        ans.append((t,tuple(out)))
                    return
                if sum(rem)<n:
                    return
                for l in range(lo,len(rows[2])):
                    a = rows[2][l]
                    b = tuple(x-y for x,y in zip(rem,a))
                    if min(b)>=0:
                        finish(out+[a],b,n-1,l)
            for a in rows[0]:
                for b in rows[1]:
                    rem = tuple(x-y-z for x,y,z in zip(N,a,b))
                    if min(rem)>=0:
                        finish([a,b],rem,t,0)
    return ans

def example(i,j,rows):
    free = [list(B) for B in blocks]
    x = free[i].pop(0)
    y = free[j].pop(0)
    shores = []
    for h,row in enumerate(rows):
        C = [x] if h==0 else [y] if h==1 else []
        for g,n in enumerate(row):
            k = n-int(h==0 and g==i)-int(h==1 and g==j)
            C += free[g][:k]
            del free[g][:k]
        shores.append(C)
    e = tuple(sorted((x,y)))
    removed = {tuple(sorted((u,v))) for h,B in enumerate(shores) for C in shores[:h]
               for u in B for v in C} & seed - {e}
    return e, removed

def multiplicity(i,j,rows):
    m = 1
    for g in range(4):
        n = sizes[g]-(g==i)-(g==j)
        for h,a in enumerate(rows):
            k = a[g]-int(h==0 and g==i)-int(h==1 and g==j)
            m *= comb(n,k)
            n -= k
    for k in Counter(rows[2:]).values():
        m //= factorial(k)
    return m
'''
with tempfile.NamedTemporaryFile(mode='w',prefix='ly24_templates_',suffix='.py',delete=False) as f:
    f.write(code)
    print("helper",f.name,flush=True)
exec(code)
tic=time.monotonic()
for i,j in [(0,2),(0,0),(1,1),(0,3),(1,3)]:
    A=profiles(i,j)
    h,emb,distinct=Counter(),Counter(),set()
    for t,rows in A:
        h[t]+=1
        emb[t]+=multiplicity(i,j,rows)
        e,R=example(i,j,rows)
        assert e not in R and all(sum(v in f for f in R)<=cap[grp[v]] for v in range(24))
        distinct.add(frozenset(R))
    print("edge types",i,j,"degree-feasible profile counts by t",sorted(h.items()),
          "labeled embeddings",sorted(emb.items()),"distinct canonical deletion masks",len(distinct),
          "seconds",round(time.monotonic()-tic,2),flush=True)
```
