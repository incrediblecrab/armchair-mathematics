```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from importlib.util import find_spec
from itertools import combinations
from ctypes.util import find_library
from shutil import which

print("Presburger backends:", {
    "modules": [s for s in ("islpy", "z3", "ppl", "cvc5", "pysmt", "ortools") if find_spec(s)],
    "libraries": {s: find_library(s) for s in ("isl", "z3", "ppl", "gmp")},
    "commands": [s for s in ("z3", "cvc5", "isl_polyhedron_sample", "barvinok", "sage") if which(s)]
}, flush=True)

# Window [p,q,5-q,5-p]. Right multiplication enumerates the same
# reflection neighbors as left multiplication, by conjugation.
E = (1, 2)
def step(y, j):
    p, q = y
    return ((1-p, q), (q, p), (p, 5-q))[j]
def run(word):
    y = E
    for j in word:
        y = step(y, j)
    return y
def maximal(y):
    return y[0] <= 0 and y[1] >= 3
def res(p):
    return (p-1) % 4 + 1
def part(y):
    p, q = y
    a, b = res(p), res(q)
    return (a, b), ((p-a)//4, (q-b)//4)

F = [(a,b) for a in range(1,5) for b in range(1,5) if b not in (a,5-a)]
D = [(0,0), (1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1), (1,-1), (-1,1)]
weights = [(1,0), (0,1), (0,-1), (-1,0)]
def heights(y, i, s):
    p, q = y
    return tuple((i-r)//4 + (v-s)//4 + 1
                 for r,v in enumerate((p,q,5-q,5-p),1))
def ranks(w):
    H = []
    for i in range(1,5):
        for s in range(1,5):
            h = sorted(heights(w,i,s), reverse=True)
            H.extend(sum(h[:m]) for m in range(1,5))
    return H

# For each finite part c, the allowed translation vector (u,v) is an
# integral octagon: g.(u,v) <= B_g. Keep the zero-slope test as well.
@lru_cache(None)
def templates(c):
    A = [dict() for g in D]
    for i in range(1,5):
        for s in range(1,5):
            h = heights(c,i,s)
            for m in range(1,5):
                idx = ((i-1)*4+s-1)*4+m-1
                for S in combinations(range(4),m):
                    g = tuple(sum(weights[r][j] for r in S) for j in (0,1))
                    C = sum(h[r] for r in S)
                    d = A[D.index(g)]
                    d[idx] = max(C,d.get(idx,C))
    return tuple(tuple(d.items()) for d in A)
def atlas(w):
    H = ranks(w)
    return {c:tuple(min(H[i]-v for i,v in row) for row in templates(c)) for c in F}
def lattice(A):
    for (a,b),B in A.items():
        if B[0] < 0:
            continue
        for u in range(-B[2], B[1]+1):
            lo = max(-B[4], -B[6]-u, u-B[7])
            hi = min(B[3], B[5]-u, u+B[8])
            for v in range(lo,hi+1):
                yield a+4*u,b+4*v

def lines(y):
    p,q = y
    return (((5-p,q),(1,0)), ((p,5-q),(0,1)),
            ((q,p),(1,-1)), ((5-q,5-p),(1,1)))
def endpoints(A, base, direction):
    c,(u,v) = part(base)
    du,dv = direction
    lo = hi = None
    for (i,j),B in zip(D,A[c]):
        h = i*du+j*dv
        b = B-i*u-j*v
        if h > 0:
            t = b//h
            hi = t if hi is None else min(hi,t)
        elif h < 0:
            t = -(b//(-h))
            lo = t if lo is None else max(lo,t)
        elif b < 0:
            return (1,0)
    assert lo is not None and hi is not None
    return lo,hi

LIMIT = 16
words = {E:()}
queue = deque([E])
while queue:
    y = queue.popleft()
    if len(words[y]) == LIMIT:
        continue
    for j in range(3):
        v = step(y,j)
        if v not in words:
            words[v] = words[y]+(j,)
            queue.append(v)

ideals, down = {E:{E}}, {}
for w,word in words.items():
    if word:
        j = word[-1]
        I = ideals[step(w,j)]
        ideals[w] = I | {step(y,j) for y in I}
    down[w] = {run(word[:i]+word[i+1:]) for i in range(len(word))}
    assert len(down[w]) == len(word)

n_checked = 0
stats = Counter()
by_part = defaultdict(Counter)
first = None
for w,word in words.items():
    A = atlas(w)
    I = ideals[w]
    assert set(lattice(A)) == I, ("order",w)
    adj = {y:set() for y in I}
    for y in I:
        for x in down[y]:
            adj[x].add(y)
            adj[y].add(x)
    for y in I:
        predicted = set()
        degree = 0
        for (p,q),(du,dv) in lines(y):
            lo,hi = endpoints(A,(p,q),(du,dv))
            degree += max(0,hi-lo+1)
            predicted.update((p+4*k*du,q+4*k*dv) for k in range(lo,hi+1))
        assert predicted == adj[y] and degree == len(predicted), ("degree",w,y)
    assert len(adj[w]) == len(word)
    n_checked += len(I)
    if not maximal(w):
        continue
    L = len(word)
    P = {y for y in I if len(adj[y]) > L}
    belowP = set().union(*(ideals[y] for y in P))
    S = by_part[part(w)[0]]
    S["tops"] += 1
    for x in I:
        if not maximal(x):
            continue
        S["pairs"] += 1
        if x in P:
            continue
        S["zeros"] += 1
        if x not in belowP:
            continue
        up = {y for y in adj[x] if len(words[y]) > len(words[x])}
        hits = up & P
        S["zeros_below_positive"] += 1
        S["misses"] += not hits
        if first is None or not hits:
            z = min((z for z in P if x in ideals[z]), key=lambda z:(len(words[z]),z))
            first = (w,x,z,L,len(adj[x]),len(adj[z]),
                     sorted((y,len(adj[y])) for y in up))
for c in sorted(by_part):
    stats.update(by_part[c])
    print("maximal top finite part",c,dict(by_part[c]))
print("Independent subword/deletion checks:",len(words),"tops;",n_checked,
      "(top,vertex) pairs; all four parameter intervals checked at each vertex.")
print("J={a,c} totals:",dict(stats))
print("First zero below a positive (or a miss if found):", first)
```
