```python
from itertools import combinations_with_replacement, product
from collections import Counter
from math import comb, prod

def K(m):
    r = m - (m % 2)
    return (1 << (m-r)) * sum(comb(r,j) for j in range((r+12)//2,r+1))

P = max(K(m)*K(62-m) for m in range(12,51))
print("benchmark", P, "maximizers", [m for m in range(12,51) if K(m)*K(62-m)==P])

def triples():
    for k in range(7):
        for mixed in combinations_with_replacement(range(1,7), k):
            u = tuple(mixed.count(i) for i in range(1,7))
            inside = [sum(bool(j & bit) for j in mixed) for bit in (1,2,4)]
            h = 30-inside[0]
            if [h+x for x in inside] != [30,30,32]:
                continue
            if u > tuple(u[j-1] for j in (2,1,3,4,6,5)):
                continue
            yield (62-k-h, *u, h)

D = list(triples())
def stats(d):
    u = d[1:7]
    h, g = d[7], d[0]
    masks, sizes = zip(*[(j,u[j-1]) for j in range(1,7) if u[j-1]])
    traces = list(product(*(range(v+1) for v in sizes)))
    cuts = []
    for t in traces:
        X = [a-sum(v for j,v in zip(masks,t) if j & bit) for bit,a in zip((1,2,4),(21,21,22))]
        V = [b-sum(s-v for j,s,v in zip(masks,sizes,t) if not j & bit) for bit,b in zip((1,2,4),(22,22,21))]
        assert len(set(b-a for a,b in zip(X,V)))==1
        cuts.append((min(X),min(V),X,V))
    cnt = Counter()
    compressed = Counter()
    mass = Counter()
    for i,t in enumerate(traces):
        l,r,X,V = cuts[i]
        # All larger x (respectively v) have identical intersection
        # (respectively common-omission) conflict behavior.
        capx = max(h+12-sum(max(0,a+b-s) for a,b,s in zip(t,t2,sizes))-c[0] for t2,c in zip(traces,cuts))
        capv = max(g+12-sum(max(0,s-a-b) for a,b,s in zip(t,t2,sizes))-c[1] for t2,c in zip(traces,cuts))
        seen = set()
        w = prod(comb(s,a) for s,a in zip(sizes,t))
        for x in range(l,h+1):
            for v in range(r,g+1):
                m = sum(bit for bit,a,b in zip((1,2,4),X,V) if x>=a and v>=b)
                assert m
                cnt[m] += 1
                mass[m] += w*comb(h,x)*comb(g,v)
                seen.add((min(x,capx),min(v,capv),m))
        compressed.update(m for _,_,m in seen)
    assert all(sum(w for m,w in mass.items() if m & b)==P for b in (1,2,4))
    return (len(traces),sum(cnt.values()),sum(compressed.values()),min(compressed[b] for b in (1,2,4)),sum(mass.values()))

print("types by moving coordinates",sorted(Counter(sum(d[1:7]) for d in D).items()))
for i,d in enumerate(D):
    print(i, d, stats(d))
```
