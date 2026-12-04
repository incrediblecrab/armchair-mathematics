```python
from pathlib import Path
src = r'''
from itertools import product
from collections import defaultdict, Counter
from functools import lru_cache

def wal(a):
    a = list(a)
    k = 1
    while k < len(a):
        for i in range(0,len(a),2*k):
            for j in range(i,i+k):
                u,v = a[j],a[j+k]
                a[j],a[j+k] = u+v,u-v
        k *= 2
    return a

@lru_cache(None)
def coord(n):
    return [sum(1<<x for x in range(1<<n) if (x>>i)&1) for i in range(n)]

def orbit(n,m):
    full = (1<<(1<<n))-1
    c = coord(n)
    low = full^c[0]
    swaps = [(c[i] & ~c[i+1],1<<i) for i in range(n-1)]
    seen = {m}
    todo = [m]
    while todo:
        t = todo.pop()
        v = [t^full,((t&low)<<1)|((t>>1)&low)]
        for mask,k in swaps:
            z = (t^(t>>k)) & mask
            v.append(t^z^(z<<k))
        for s in v:
            if s not in seen:
                seen.add(s)
                todo.append(s)
    return seen

def reps(n,candidates):
    unseen = set(candidates)
    out = []
    while unseen:
        t = unseen.pop()
        o = orbit(n,t)
        unseen.difference_update(o)
        out.append(min(o))
    return sorted(out)

def spec(n,m):
    return wal((m>>x)&1 for x in range(1<<n))

def degree(n,m):
    return max((i.bit_count() for i,c in enumerate(spec(n,m)) if c),default=0)

def depends(n,m):
    return all((m^(m>> (1<<i))) & ~c & ((1<<(1<<n))-1) for i,c in enumerate(coord(n)))

def extend(n,d,prev):  # n is the smaller dimension
    bucket = defaultdict(list)
    top = [i for i in range(1<<n) if i.bit_count()==d]
    for g in prev:
        for h in orbit(n,g):
            a = spec(n,h)
            bucket[tuple(a[i] for i in top)].append(h)
    cand = set()
    for g in prev:
        a = spec(n,g)
        for h in bucket[tuple(a[i] for i in top)]:
            cand.add(g | (h << (1<<n)))
    return reps(n+1,cand)

r4 = reps(4,range(1<<16))
c4 = [m for m in r4 if degree(4,m)<=3]
c5 = extend(4,3,c4)
'''
Path("biasgate.py").write_text(src)
exec(src)
print("four-variable classes by degree:",sorted(Counter(degree(4,m) for m in r4).items()))
print("cubic classes through five bits:",len(c4),len(c5))
print("five essential bits:",[hex(m) for m in c5 if depends(5,m)])
```
