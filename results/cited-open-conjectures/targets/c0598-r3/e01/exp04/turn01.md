```python
from itertools import combinations, product
from collections import Counter

A = tuple(range(6))
D = tuple((a,b) for a,b in combinations(A,2) if b-a not in (1,5))
def images(S):
    return [tuple(sorted(tuple(sorted(((s*a+t)%6,(s*b+t)%6))) for a,b in S))
            for s in (1,-1) for t in A]

def pair_graph(S,w,mode):
    n = 6+2*w
    N = [0]*n
    def edge(a,b):
        N[a] |= 1<<b
        N[b] |= 1<<a
    for a in A:
        edge(a,(a+1)%6)
    for f,(a,b) in enumerate(S):
        for i in range(w):
            v = 6+f*w+i
            edge(v,a); edge(v,b)
            for j in range(i):
                edge(v,6+f*w+j)
    for i,j in product(range(w),repeat=2):
        if mode & (1 if i==j else 2):
            edge(6+i,6+w+j)
    return N

def p6(N,w):
    # Fold equal closed neighbourhoods. An induced P6 cannot use two true twins.
    seen = set()
    live = 0
    for v,row in enumerate(N):
        closed = row | (1<<v)
        if closed not in seen:
            live |= 1<<v
            seen.add(closed)
    def extend(path,allowed,nexts,labels):
        if len(path)==6:
            return path
        while nexts:
            b = nexts & -nexts
            nexts ^= b
            v = b.bit_length()-1
            label = (v-6)%w if v>=6 else -1
            if label>labels:
                continue
            res = extend(path+(v,), allowed & ~(b|N[v]), allowed & N[v],
                         max(labels,label+1))
            if res:
                return res
    for v in range(len(N)):
        if live>>v&1 and (v<6 or (v-6)%w==0):
            res = extend((v,),live & ~((1<<v)|N[v]),live & N[v],int(v>=6))
            if res:
                assert all(bool(N[x]>>y&1)==(j==i+1)
                           for i,x in enumerate(res) for j,y in enumerate(res) if i<j)
                return res

reps = sorted({min(images(S)) for S in combinations(D,2)})
domains = {}
print("Pair-orbit representatives; allowed modes: 0=none, 1=equal, 2=unequal, 3=all.")
for S in reps:
    row = []
    for w in range(1,7):
        modes = (0,3) if w==1 else range(4)
        ok = tuple(m for m in modes if not p6(pair_graph(S,w,m),w))
        domains[S,w] = ok
        row.append(''.join(map(str,ok)) or '-')
    print(S, *row)

triples = [set(T) for T in combinations(A,3)
           if all(any((a-b)%6 in (0,1,5) for b in T) for a in A)]
for w in (1,2,6):
    remain = Counter()
    no_anchor_dom = Counter()
    orbit_count = Counter()
    assignments = Counter()
    for m in range(10):
        for S in combinations(D,m):
            opts = [domains[min(images(P)),w] for P in combinations(S,2)]
            if not all(opts):
                continue
            remain[m] += 1
            if any(all(T.intersection(d) for d in S) for T in triples):
                continue
            no_anchor_dom[m] += 1
            if S==min(images(S)):
                orbit_count[m] += 1
                n=1
                for opt in opts:
                    n *= len(opt)
                assignments[m] += n
    print("width",w,"by #fibres 0..9")
    for name,c in [('pair-compatible subsets',remain),('not 3-anchor dominated',no_anchor_dom),
                   ('their subset orbits',orbit_count),('raw mode assignments on reps',assignments)]:
        print(name,[c[m] for m in range(10)])
```
