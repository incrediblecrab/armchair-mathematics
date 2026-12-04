```python
from itertools import product, combinations
from collections import Counter

def norm(v):
    s = next(x for x in v if x % 3) % 3
    return tuple(s*x % 3 for x in v)

def rays(d):
    return [v for v in product(range(3), repeat=d) if any(v) and norm(v) == v]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

# At order 40, all normals are used. If a_x(x)=0, put cops on x
# and on the owners of two normals completing a_x to a basis of x^perp.
# The unique common zero is then occupied. Test whether all flags can
# be nonincident, even just on one projective plane U. Each restriction
# ker(a_x) intersect U must be a line missing x, reciprocal on U.
U = rays(3)
L = [sum(1 << j for j,y in enumerate(U) if sum(a*b for a,b in zip(x,y))%3 == 0)
     for x in U]
dom = [sum(1 << j for j,h in enumerate(L) if not (h >> i & 1))
       for i in range(len(U))]
nodes = Counter()
def local(D, free):
    nodes[len(U)-free.bit_count()] += 1
    if not free:
        return 1
    i = min(bits(free), key=lambda j: (D[j].bit_count(), j))
    rest = free ^ (1 << i)
    total = 0
    for a in bits(D[i]):
        E = D.copy()
        for j in bits(rest):
            E[j] &= L[i] if L[a] >> j & 1 else ~L[i]
            if not E[j]:
                break
        else:
            total += local(E, rest)
    return total

print("full d=4: plane restriction, domain sizes, solutions, recursion nodes by depth:",
      len(U), sorted(set(x.bit_count() for x in dom)), local(dom, (1<<13)-1),
      sorted(nodes.items()), flush=True)

P = rays(4)
n = len(P)
ix = {v:i for i,v in enumerate(P)}
F = (1<<n)-1
def form(x,y):
    return (x[0]*y[2] + x[1]*y[3] + x[2]*y[0] + x[3]*y[1])%3

# det([[a,b],[c,d]])=x1*x3+x2*x4. Row operations and transposition
# induce projective similitudes, so each orbit representative suffices.
G = []
for k in range(4):
    perm = []
    for x1,x2,x3,x4 in P:
        a,b,c,d = x1,x2,-x4,x3
        a,b,c,d = [(c,d,a,b), (a,b,c+a,d+b), (-a,-b,c,d), (a,c,b,d)][k]
        perm.append(ix[norm((a,b,d,-c))])
    assert len(set(perm)) == n
    assert all(bool(form(P[i],P[j])) == bool(form(P[perm[i]],P[perm[j]]))
               for i in range(n) for j in range(n))
    G.append(perm)

def canonical(a,b,c,d):
    if a>b: a,b = b,a
    if c>d: c,d = d,c
    return (a,b,c,d) if a<c else (c,d,a,b)

seen = set()
reps = []
for a,b,c,d in combinations(range(n),4):
    for seed in ((a,b,c,d), (a,c,b,d), (a,d,b,c)):
        if seed in seen:
            continue
        seen.add(seed)
        queue = [seed]
        for i,j,k,l in queue:
            for g in G:
                t = canonical(g[i],g[j],g[k],g[l])
                if t not in seen:
                    seen.add(t)
                    queue.append(t)
        reps.append((seed,len(queue)))
assert len(seen) == 274170 == sum(w for _,w in reps)
print("two swaps: representatives and orbit-size distribution:",
      len(reps), sorted(Counter(w for _,w in reps).items()), flush=True)

base = [sum(1<<j for j,y in enumerate(P) if form(x,y)) for x in P]
def adjacency(t):
    s = list(range(n))
    a,b,c,d = t
    s[a],s[b],s[c],s[d] = b,a,d,c
    return [sum(1<<j for j in range(n) if i!=j and
                (base[s[i]]>>j & 1) and (base[s[j]]>>i & 1)) for i in range(n)]

def paths(A, mandatory):
    # A vertex set inducing P6 has precisely two traversal orders.
    out = set()
    def walk(start,last,used,allowed,depth):
        choices = A[last] & allowed
        if depth == 5:
            for j in bits(choices & ~((1<<(start+1))-1)):
                mask = used | (1<<j)
                assert mask & mandatory
                out.add(mask)
            return
        nxt = allowed & ~A[last]
        for j in bits(choices):
            walk(start,j,used | (1<<j),nxt,depth+1)
    for i in range(n):
        walk(i,i,1<<i,F ^ (1<<i),1)
    return out

def chordal(A,S):
    while S.bit_count() >= 4:
        for i in bits(S):
            N = A[i] & S
            if all(N & ~(A[j] | (1<<j)) == 0 for j in bits(N)):
                S ^= 1<<i
                break
        else:
            return False
    return True

def compatible(A):
    C = [0]*n
    for i,j in combinations(range(n),2):
        residual = F & ~(A[i] | A[j] | (1<<i) | (1<<j))
        # If retained, this pair can stay put. Any induced subgraph of
        # its chordal residual has cop-win components for the third cop.
        if not chordal(A,residual):
            C[i] |= 1<<j
            C[j] |= 1<<i
    return C

def maximum(C,M,forbidden):
    avail = F ^ M
    for i in bits(M):
        if M & ~(C[i] | (1<<i)):
            return 0
        avail &= C[i]
    forbidden = {p & ~M for p in forbidden if not p & ~(avail | M)}
    if 0 in forbidden:
        return 0
    byvertex = [[] for _ in P]
    for f in forbidden:
        for i in bits(f):
            byvertex[i].append(f)
    best = M.bit_count()
    def rec(sel, todo, size):
        nonlocal best
        if size > best:
            best = size
        while size + todo.bit_count() > best:
            b = todo & -todo
            todo ^= b
            i = b.bit_length()-1
            new = sel | b
            if not any(f & ~new == 0 for f in byvertex[i]):
                rec(new, todo & C[i], size+1)
    rec(0,avail,best)
    return best

hist = Counter()
weighted = Counter()
totalpaths = 0
minp = None
maxp = 0
bestcase = None
for t,w in reps:
    M = sum(1<<i for i in t)
    A = adjacency(t)
    pp = paths(A,M)
    count = len(pp)
    totalpaths += w*count
    minp = count if minp is None else min(minp,count)
    maxp = max(maxp,count)
    C = compatible(A)
    bound = maximum(C,M,())
    joint = maximum(C,M,pp) if bound else 0
    hist[bound,joint] += 1
    weighted[bound,joint] += w
    if bestcase is None or joint > bestcase[0]:
        bestcase = (joint,t,w,count)
print("full-host unoriented induced P6 counts: min,max,weighted total:",minp,maxp,totalpaths)
print("(max retained avoiding hereditary guard pairs, max also avoiding P6): (orbits,labeled)")
print({k:(hist[k],weighted[k]) for k in sorted(hist)})
print("largest joint bound and an attaining orbit (0 means mandatory rays already conflict):",
      bestcase, flush=True)
```
