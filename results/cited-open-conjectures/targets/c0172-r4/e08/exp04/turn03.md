```python
from collections import deque
from functools import lru_cache
from itertools import combinations
from time import monotonic
import numpy as np

# Self-contained: no files from earlier runs are needed.
def faces(l, r, d):
    f = [(0, 1, 3)]
    if l and r:
        f += [(1, 3, 4), (1, 4, 2)] if d == 0 else [(1, 3, 2), (2, 3, 4)]
    elif l:
        f += [(1, 2, 3)]
    elif r:
        f += [(1, 3, 4)]
    return f

S = [(l, r, d, m) for l in (0, 1) for r in (0, 1)
     for d in range(1 + l*r) for m in range(1 << len(faces(l, r, d)))]
succ = [[j for j, t in enumerate(S) if s[1] == t[0]] for s in S]
width = [4**(2+l+r) for l,r,_,_ in S]
low = [(1 << w)-1 for w in width]
fresh = [sum(1 << j for j in range(w) if j % 4 not in (1, 2)) for w in width]
pop = np.array([s.bit_count() for s in range(16)])

@lru_cache(None)
def rows(e, r):
    a,b,d,m = S[e]
    bb,c,g,n = S[r]
    assert b == bb
    A,B,C = (4**(1+h) for h in (a,b,c))
    i,j,k = np.ogrid[:A,:B,:C]
    col = [0,i%4,i//4,j%4,j//4,k%4,k//4]
    lf = faces(a,b,d)
    rf = [tuple(t+2 if t else 0 for t in f) for f in faces(b,c,g)]
    lm = [f for u,f in enumerate(lf) if m>>u & 1]
    rm = [f for u,f in enumerate(rf) if n>>u & 1]
    good = np.ones((A,B,C), dtype=bool)
    for f in rm:
        for u,v in combinations(f,2):
            good &= col[u] != col[v]
    for v in range(3,4+b):
        if any(v in f for f in lm+rm):
            continue
        nbr = set().union(*(set(f)-{v} for f in lf+rf if v in f))
        colors = 0
        for u in nbr:
            colors = colors | (1 << col[u])
        good &= pop[colors] >= min(3,len(nbr))
    bits = good.astype(np.int64) @ (1 << np.arange(C))
    return tuple(int(bits[i,j]) << (j*C) for i in range(A) for j in range(B))

@lru_cache(120000)
def image(e,r,z):
    row = rows(e,r)
    q = 0
    while z:
        b = z & -z
        q |= row[b.bit_length()-1]
        z -= b
    return q

# Anchor at any short->tall sector, with hub 0, x_left=1, x_right=2.
# Retain independent walks for y_right=0 and 3. These restrictions are
# sufficient for a positive certificate, never for a negative one.
orig = (1 << (16+2), 1 << (16+2+4*3))
def initial(a):
    w = width[a]
    return sum((u | ((u if S[a][3]&1 else 0)<<w)) << (2*j*w)
               for j,u in enumerate(orig))

@lru_cache(100000)
def step(e,r,z):
    w,v = width[e],width[r]
    out = 0
    for j in range(2):
        all_ = image(e,r,z & low[e])
        z >>= w
        ok = all_ if S[r][3]&1 else ((all_ & fresh[r]) | image(e,r,z & low[e]))
        z >>= w
        out |= (all_ | (ok<<v)) << (2*j*v)
    return out

def accepts(a,e,z):
    if S[e][1] != S[a][0]:
        return True  # Not a cyclic word.
    q = step(e,a,z)
    return any((q >> ((2*j+1)*width[a])) & u for j,u in enumerate(orig))

def search(a,seconds):
    deadline = monotonic()+seconds
    D = [dict() for _ in S]
    queue = deque()
    inserted = tested = failures = 0
    first_bad = None
    depth = 3

    def put(e,z,p):
        nonlocal inserted,failures,first_bad
        bucket = D[e]
        if z in bucket or any(t & z == t for t in bucket):
            return
        for t in [t for t in bucket if t & z == z]:
            del bucket[t]
        bucket[z] = p
        inserted += 1
        queue.append((e,z))
        if not accepts(a,e,z):
            failures += 1
            if first_bad is None:
                first_bad = tuple(S[i] for i in p)

    # Seed *every* legal three-sector prefix, cyclic or not. Every longer
    # word is covered by repeated monotone extension and subset pruning.
    for e in succ[a]:
        z = step(a,e,initial(a))
        for r in succ[e]:
            put(r,step(e,r,z),(a,e,r))
    while queue and monotonic() < deadline:
        e,z = queue.popleft()
        if z not in D[e]:
            continue
        p = D[e][z]
        depth = max(depth,len(p))
        for r in succ[e]:
            tested += 1
            put(r,step(e,r,z),p+(r,))
    print("anchor",S[a],"saturated",not queue,"retained",sum(map(len,D)),
          "insertions",inserted,"successor tests",tested,"max expanded length",depth,
          "failed restricted tests",failures,"first restricted failure",first_bad,
          flush=True)
    if not queue:
        # Only the final antichain is needed for the inductive certificate.
        assert all(any(t & q == t for t in D[r])
                   for e,d in enumerate(D) for z in d for r in succ[e]
                   for q in (step(e,r,z),))
        print("final cyclic profiles",sum(len(d) for e,d in enumerate(D) if S[e][1]==0),
              "of which nonclosing",sum(not accepts(a,e,z)
              for e,d in enumerate(D) if S[e][1]==0 for z in d),flush=True)

for a,s in enumerate(S):
    if s[:2] == (0,1):
        search(a,55)
```
