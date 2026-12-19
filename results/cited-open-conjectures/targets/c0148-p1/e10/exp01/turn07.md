```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate

def parts(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for w in parts(n-a, a):
            yield (a,) + w

def stat(v):
    return sum(i*a for i,a in enumerate(v))

def rep(v, d):
    n = sum(v)
    b = sorted(d*i+a for i,a in enumerate(v+(0,)*(n-len(v))))
    u = tuple(x-d*i for i,x in enumerate(b))
    assert min(u) >= 0 and all(0 <= a-b <= d for a,b in zip(u,u[1:]+(0,)))
    return tuple(filter(None,u))

@cache
def near_count(v):
    caps = tuple(accumulate(v))
    n = sum(v)
    out = Counter()
    def visit(i, used, prev, dist):
        if used == n:
            out[dist] += 1
            return
        cap = caps[i] if i<len(v) else n
        for a in range(max(1, cap-used+dist-5), min(prev, cap-used)+1):
            visit(i+1, used+a, a, dist+cap-used-a)
    visit(0,0,v[0],0)
    assert out.pop(0)==1
    return sum(out.values())

def downset_sizes(P,n):
    masks = [[0]*(n+1) for _ in range(n)]
    for j,w in enumerate(P):
        b = 1<<j
        for i,k in enumerate(accumulate(w+(0,)*(n-len(w)))):
            masks[i][k] |= b
    for row in masks:
        for i in range(1,n+1):
            row[i] |= row[i-1]
    result = {}
    for w in P:
        b = (1<<len(P))-1
        for i,k in enumerate(accumulate(w[:-1])):
            b &= masks[i][k]
        result[w] = b.bit_count()
    return result

total=defaultdict(Counter)
benchmark=(6,5,4,3,2,1,1,1)
for n in range(23,31):
    P=list(parts(n,n))
    down=downset_sizes(P,n)
    for d in (1,2,3):
        F=Counter(rep(v,d) for v in P)
        c=Counter()
        for u,f in F.items():
            if len(u)>=4 and u[0]>=5:
                m=near_count(u)
                c['large_reps']+=1
                c['original_shapes']+=f
                c['direct_positive']+=m
                c['positive_including_transfers']+=f*m
        for v in P:
            u=rep(v,d)
            assert all(x>=y for x,y in zip(accumulate(v+(0,)*n),accumulate(u)))
            z=down[v]-down[u]
            assert z>=0
            c['new_support_zeros_all_reps']+=z
            if len(u)>=4 and u[0]>=5:
                c['new_support_zeros_large_reps']+=z
        total[d].update(c)
        if n==23 and d==1:
            v=(8,5,4,3,2,1)
            assert rep(v,d)==benchmark
            print("benchmark fiber size, original, representative, transfer shift:",
                  F[benchmark],v,benchmark,d*(stat(benchmark)-stat(v)))
for d,c in total.items():
    print("d =",d,dict(c))
s=sum(total.values(),Counter())
assert [total[d]['direct_positive'] for d in (1,2,3)]==[3488,52899,136155]
print("ALL",dict(s))
```
