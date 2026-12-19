```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

R = 496
E = list(combinations(range(4,9), 2))
idx = {e:i for i,e in enumerate(E)}

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A)) + (m,)

def seed(a,b,c):
    A = tuple(15^(1<<i) for i in range(4))
    labels = [4]*a+[8]*b+[12]*(5-a-b)
    for i,mark in enumerate(labels,4):
        A = add(A, mark | sum(1<<j for j in range(4,i) if c>>idx[j,i]&1))
    return A

def orbits(a,b):
    labels = [4]*a+[8]*b+[12]*(5-a-b)
    maps = []
    for p in permutations(range(5)):
        if [labels[j] for j in p] in (labels,[{4:8,8:4,12:12}[m] for m in labels]):
            maps.append([idx[tuple(sorted((4+p[i-4],4+p[j-4])))] for i,j in E])
    unseen = set(range(1024))
    while unseen:
        c = min(unseen)
        unseen.difference_update(sum(1<<p[k] for k in bits(c)) for p in maps)
        yield c

@lru_cache(maxsize=8192)
def free(A):
    def dfs(v,avail,n):
        nxt = avail & A[v]
        if n == 5:
            return bool(nxt)
        rem = avail & ~A[v]
        return any(dfs(y,rem,n+1) for y in bits(nxt))
    return not any(dfs(i,((1<<len(A))-1)^(1<<i),1) for i in range(len(A)))

@lru_cache(maxsize=8192)
def direct(A):
    N = [m | (1<<i) for i,m in enumerate(A)]
    assert ((1<<len(A))-1) & ~(N[0]|N[1]) == R
    W = [R & ~m for m in N]
    while True:
        spread = []
        for m in W:
            s = 0
            for r in bits(m):
                s |= N[r] & R
            spread.append(s)
        new = W.copy()
        for x,m in enumerate(N):
            for y in bits(m):
                new[x] &= spread[y]
        if W == new:
            break
        W = new
    ok = 0
    for r in range(4,len(A)):
        color = A[r]&15
        if color.bit_count() == 1 and all(
            not (N[y] & (15^color)) or (N[r] & W[y]) for y in range(len(A))
        ):
            ok |= 1<<r
    return ok

def subsets(m):
    s = m
    while s:
        yield s
        s = (s-1)&m

def residual_options(A):
    ok = direct(A)
    L = sum(1<<r for r in range(4,9) if A[r]&15 == 4)
    H = sum(1<<r for r in range(4,9) if A[r]&15 == 8)
    for l in subsets(L&ok):
        for h in subsets(H&ok):
            if all(A[r]&h for r in bits(l)) and all(A[r]&l for r in bits(h)):
                yield l,h

# Each branch chooses exactly which residual private starts are winning.
# Every appended vertex is a designated winning witness, not a generic vertex.
# A missing obligation cannot use an old residual vertex of color 0 or 1.
def append_witness(A,l,h,color,r=None):
    for res in range(32):
        m0 = res<<4
        if not (m0&l and m0&h):
            continue
        for extra in range(1<<(len(A)-9)):
            m = (1<<color) | m0 | (extra<<9)
            if r is not None and not (m & (1<<r)):
                continue
            B = add(A,m)
            if not free(B):
                continue
            required = l | h | (((1<<(len(B)-9))-1)<<9)
            if not (required & ~direct(B)):
                yield B

MAX_EXT = 5
def explore(a,b):
    counts = Counter()
    roots = set()
    examples = {}
    seen = set()
    def visit(c,A,l,h):
        key = (A,l,h)
        if key in seen:
            return
        seen.add(key)
        d = len(A)-9
        counts[d,"nodes"] += 1
        if d == 1:
            roots.add((c,A[-1]))
        D = [sum(1<<r for r in range(9,len(A)) if A[r]&15 == 1<<j)
             for j in (0,1)] + [l,h]
        missing = [(r,j) for i,m in enumerate(D) for r in bits(m)
                   for j in (0,1) if j!=i and not (A[r]&D[j])]
        if not missing:
            kind = "switch-closed"
        elif d == MAX_EXT:
            kind = "depth-limited"
        else:
            # Existing adjacent designated witnesses already satisfy obligations.
            # Choose the missing obligation with the fewest viable new attachments.
            best = None
            for r,j in missing:
                children = list(append_witness(A,l,h,j,r))
                if not children:
                    counts[d,"no extension"] += 1
                    return
                if best is None or len(children)<len(best):
                    best = children
            for B in best:
                visit(c,B,l,h)
            return
        counts[d,kind] += 1
        examples.setdefault(kind,(c,l,h,tuple(A[i]&((1<<i)-1) for i in range(9,len(A)))))
    for c in orbits(a,b):
        A = seed(a,b,c)
        if free(A):
            for l,h in residual_options(A):
                counts[0,"annotated"] += 1
                for B in append_witness(A,l,h,0):
                    visit(c,B,l,h)
    print("shape",(a,b,5-a-b),"first viable (code,attachment) pairs",sorted(roots))
    print("counts",sorted(counts.items()))
    print("representatives of unclosed outcomes",examples,flush=True)

for a,b in [(2,2),(2,3)]:
    explore(a,b)
```
