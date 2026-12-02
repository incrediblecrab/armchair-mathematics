```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from hashlib import sha256

# Independent upper bound: a witness requires an all-zero rectangle of
# interior arcs. Join rectangles subject to *exact* feasible degree margins,
# without even requiring strong connectivity or equality in the boundary.
bits = [tuple(i for i in range(8) if m >> i & 1) for m in range(256)]
full = 255
base = tuple(full ^ (1 << i) for i in range(8))
types = [(n,c) for n in range(1,14) for c in range(1 + n%2)]
hist, local, pre = Counter(), Counter(), Counter()
transcript = sha256()
exceptional = []
best = -1
leaders = []

def maximal(ms):
    ans = []
    for m in sorted(set(ms), key=lambda x: (-x.bit_count(), x)):
        if not any((m & a) == m for a in ans):
            ans.append(m)
    return ans

def submasks(m):
    s = m
    while True:
        yield s
        if not s:
            return
        s = (s-1) & m

def side(pairs):
    H = [sum(1 << x for y,x in pairs if y == i) for i in range(8)]
    r = tuple(5 - m.bit_count() for m in H)
    assert sum(r) == 28
    @lru_cache(None)
    def feasible(A):
        if any(a.bit_count() < v for a,v in zip(A,r)):
            return False
        cols = [sum((a >> j) & 1 for a in A) for j in range(8)]
        if min(cols) < 3 or sum(min(4,c) for c in cols) < 28:
            return False
        # A flow of 28 must saturate source->row (r_i), column->sink (3)
        # and bonus->sink (4). Row->column capacities are 1 on A and
        # column->bonus capacities are 1. Minimize each cut over its row
        # set and the location of bonus, keeping source-side columns C fixed.
        for C in range(256):
            c = C.bit_count()
            demand = sum(max(0, v-(a & (255^C)).bit_count()) for a,v in zip(A,r))
            if demand > 3*c + min(4,c):
                return False
        return True
    assert feasible(base)
    patterns = set()
    for U in range(1,256):
        counts = [sum((H[i] >> j) & 1 for i in bits[U]) for j in range(8)]
        t = 4-sum(bool(d) for d in counts)
        if not 0 <= t <= 8-U.bit_count():
            continue
        mark = sum(1 << e for e,(i,j) in enumerate(pairs) if U >> i & 1 and counts[j]==1)
        if not mark:
            continue
        for T in combinations(bits[255^U],t):
            UW = U | sum(1<<j for j in T)
            A = tuple(a & UW if U >> i & 1 else a for i,a in enumerate(base))
            if feasible(A):
                patterns.add((mark,A))
    options = [[(m,A) for m,A in sorted(patterns) if m >> e & 1] for e in range(12)]
    union = sum(1 << e for e in range(12) if options[e])
    @lru_cache(None)
    def realize(M,A):
        if not M:
            return True
        e = min((e for e in range(12) if M >> e & 1), key=lambda e:len(options[e]))
        for m,B in options[e]:
            AB = tuple(a & b for a,b in zip(A,B))
            if feasible(AB) and realize(M & ~m, AB):
                return True
        return False
    maxima = []
    for M in sorted(submasks(union),key=lambda m:(-m.bit_count(),m)):
        if not any((M & a) == M for a in maxima) and realize(M,base):
            maxima.append(M)
    feasible.cache_clear()
    realize.cache_clear()
    return union, maxima, len(patterns)

for shape in combinations_with_replacement(types,4):
    if sum(n for n,c in shape)!=16 or sum(n//2+(n%2)*(1-c) for n,c in shape)!=8:
        continue
    ids = [0,0]
    E = []
    for n,c in shape:
        p = []
        for j in range(n):
            col = (c+j)%2
            p.append((col,ids[col]))
            ids[col]+=1
        for a,b in zip(p,p[1:]):
            E.append((a[1],b[1]) if not a[0] else (b[1],a[1]))
    assert ids == [8,8] and len(E)==12
    y,Y,ny = side(E)
    x,X,nx = side([(j,i) for i,j in E])
    individual = (y|x).bit_count()
    local[individual] += 1
    join = maximal(a|b for a in Y for b in X)
    high = max(m.bit_count() for m in join)
    hist[high] += 1
    pre[(individual,high)] += 1
    transcript.update(repr((shape,E,y,x,sorted(Y),sorted(X),sorted(join))).encode()+b"\n")
    if high > best:
        best,leaders = high,[]
    if high==best:
        leaders.append((shape, max(join,key=int.bit_count), ny,nx))
    if individual==12:
        exceptional.append((shape,E,ny,nx,sorted(Y),sorted(X),high))
print("exact individual degree-feasible support histogram:",sorted(local.items()))
print("maximum joint support histogram under zero-rectangle relaxation:",sorted(hist.items()))
print("individual -> joint:", sorted(pre.items()))
print("all-12 individual survivors (shape,heavy edges,pattern counts,maximal masks per side,bound):",exceptional)
print("leaders (shape,one union mask,pattern counts):",leaders)
print("full enumeration sha256:",transcript.hexdigest())
```
