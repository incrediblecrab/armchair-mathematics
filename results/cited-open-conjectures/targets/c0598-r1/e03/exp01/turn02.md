```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

# a,b,c,z,r,A,B,C = 0,...,7. Each required state is (cop triple, robber).
initial = (((0,1,2),4), ((1,2,3),5), ((0,2,3),6), ((0,1,3),7))
def seed(mask):
    g = [0]*8
    for i,j in ([(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),
                 (4,5),(4,6),(4,7)] +
                [e for k,e in enumerate([(5,6),(5,7),(6,7)]) if mask>>k&1]):
        g[i] |= 1<<j
        g[j] |= 1<<i
    return tuple(g)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def add(g,m):
    return tuple(x | ((m>>i&1)<<len(g)) for i,x in enumerate(g)) + (m,)

# Exact induced-P6 exclusions for a new vertex. A forbidden signature
# is determined on five old vertices. Store sets of signatures as integers.
pairs = tuple(combinations(range(5),2))
bad = [set() for _ in range(1024)]
for p in permutations(range(6)):
    if p[0] < p[-1]:
        E = {tuple(sorted(e)) for e in zip(p,p[1:])}
        bad[sum(1<<j for j,e in enumerate(pairs) if e in E)].add(
            sum(1<<i for i in range(5) if (i,5) in E))

@lru_cache(None)
def tables(n):
    U = (1<<(1<<n))-1
    pos = tuple((U//((1<<(1<<i))+1))<<(1<<i) for i in range(n))
    return U,pos,tuple(U^p for p in pos)

@lru_cache(maxsize=50000)
def banned(n,s,code):
    U,P,Q = tables(n)
    out = 0
    for m in bad[code]:
        t = U
        for j,i in enumerate(s):
            t &= (P if m>>j&1 else Q)[i]
        out |= t
    return out

def allowed(g,parent=None):
    n = len(g)
    if parent is None:
        ext = tables(n)[0]
        subsets = combinations(range(n),5)
    else:
        ext = parent | (parent<<(1<<(n-1)))
        subsets = (s+(n-1,) for s in combinations(range(n-1),4))
    for s in subsets:
        code = sum((g[s[i]]>>s[j]&1)<<k for k,(i,j) in enumerate(pairs))
        if bad[code]:
            ext &= ~banned(n,s,code)
    return ext

@lru_cache(maxsize=60000)
def avoid(n,d):
    t = tables(n)[0]
    for v in d:
        t &= tables(n)[2][v]
    return t

def branch(g,ext,required):
    n = len(g)
    closed = tuple(row|1<<v for v,row in enumerate(g))
    moves = {}
    best = None
    for cops,r in required:
        assert all(not (closed[v]>>r&1) for v in cops)
        if cops not in moves:
            moves[cops] = sorted({tuple(sorted(x)) for x in product(
                *(tuple(bits(closed[v])) for v in cops))})
        incident = tables(n)[1][r] & ext
        for d in moves[cops]:
            blocked = closed[d[0]] | closed[d[1]] | closed[d[2]]
            if closed[r] & ~blocked:
                # Not assigning this reply yet is a relaxation, never a prune.
                continue
            fresh = incident & avoid(n,d)
            key = (fresh.bit_count(),r,d)
            if best is None or key < best[0]:
                best = (key,fresh)
            if not fresh:
                return best
    return best

def fixedpoint(g):
    from itertools import combinations_with_replacement
    n = len(g)
    closed = [x|1<<i for i,x in enumerate(g)]
    C = list(combinations_with_replacement(range(n),3))
    ix = {c:i for i,c in enumerate(C)}
    moves = [{ix[tuple(sorted(t))] for t in product(*(bits(closed[v]) for v in c))}
             for c in C]
    S = [((1<<n)-1) & ~(closed[i]|closed[j]|closed[k]) for i,j,k in C]
    while True:
        touch = []
        for s in S:
            u = 0
            for v in bits(s):
                u |= closed[v]
            touch.append(u)
        T = S.copy()
        for i,ds in enumerate(moves):
            for d in ds:
                T[i] &= touch[d]
        if T == S:
            return sum(bool(s) for s in S),len(S)
        S = T

# Depth is an extension cutoff, not a game horizon. A failure at a node
# rules out every induced supergraph on that branch, with no order bound.
limit = 12
for mask in [0,1,2,3,4,6,7]:
    counts = Counter()
    witnesses = {}
    root = seed(mask)
    E = allowed(root)
    assert E.bit_count() == {0:132,1:122,2:132,3:130,4:120,6:138,7:132}[mask]
    def visit(g,ext,req,history):
        n = len(g)
        b = branch(g,ext,req)
        if b is None:
            counts[n,"all obligations have old replies"] += 1
            rows,total = fixedpoint(g)
            if rows == total:
                print("CANDIDATE",mask,history,g,rows,total,flush=True)
            return
        (size,r,d),fresh = b
        if n == 8:
            print("mask",mask,"first forced move: from robber",r,"to cop triple",d,
                  "possible fresh signatures",list(bits(fresh)),flush=True)
        if not size:
            counts[n,"impossible"] += 1
            witnesses.setdefault("first contradiction",(history,r,d))
        elif n == limit:
            counts[n,"unresolved"] += 1
            witnesses.setdefault("first unresolved",(history,r,d,size))
        else:
            counts[n,"branched"] += 1
            for m in bits(fresh):
                h = add(g,m)
                visit(h,allowed(h,ext),req+((d,n),),history+((r,d,m),))
    visit(root,E,initial,())
    print("counts",sorted(counts.items()),"examples",witnesses,flush=True)
```
