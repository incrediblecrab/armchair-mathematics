```python
from itertools import combinations
from functools import cache
from heapq import heappush, heappop
from pysat.solvers import Solver
from pysat.card import ITotalizer

# Extract an explicit realization of the extremal signature with S=F={-1}.
# Use a subdivided K3,3 as the seed. Label each new block's output 0 and input 1.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def graph(n, edges):
    a = [0]*n
    for i,j in edges:
        assert i != j and not (a[i] >> j & 1)
        a[i] |= 1 << j
        a[j] |= 1 << i
    return tuple(a)

def edges(a):
    return [(i,j) for i,m in enumerate(a) for j in bits(m) if i < j]

def connected(a):
    seen = todo = 1
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen.bit_count() == len(a)

def blocks(n):
    # Add an auxiliary vertex 0 adjacent to both ports. Scanning in discovery
    # order labels its two neighbors 1,2, in either possible port order.
    N = n+1
    a = [0]*N
    def rec(i,t):
        if i == N:
            b = tuple(m >> 1 for m in a[1:])
            if connected(b):
                yield b
            return
        if i == t:
            return
        k = (2 if i == 0 else 3) - a[i].bit_count()
        avail = [j for j in range(i+1,t) if a[j].bit_count() < 3]
        for h in range(max(0,k-N+t), min(k,len(avail))+1):
            new = tuple(range(t,t+k-h))
            for old in combinations(avail,h):
                js = old+new
                m = sum(1 << j for j in js)
                a[i] ^= m
                for j in js:
                    a[j] ^= 1 << i
                yield from rec(i+1,t+len(new))
                for j in js:
                    a[j] ^= 1 << i
                a[i] ^= m
    yield from rec(0,1)

@cache
def masks(n):
    M = 1 << (n-1)
    U = (1 << M)-1
    col = [U]
    for v in range(1,n):
        h = 1 << (v-1)
        col.append((U // ((1 << (2*h))-1)) * (((1 << h)-1) << h))
    weight = {}
    for j in range(M):
        d = 2*(1+j.bit_count())-n
        weight[d] = weight.get(d,0) | 1 << j
    wedge = {(i,j,k):(col[i]^col[j]) | (col[i]^col[k])
             for i,j,k in combinations(range(n),3)}
    return U,col,weight,wedge

def table(a):
    legal,col,weight,wedge = masks(len(a))
    for v,m in enumerate(a):
        for x,y in combinations(bits(m),2):
            legal &= wedge[tuple(sorted((v,x,y)))]
    def free(v):
        x,y = bits(a[v])
        return (col[v]^col[x]) & (col[v]^col[y])
    f0,f1 = free(0), free(1)
    rows = []
    for r in (False,True):
        for sign in (-1,1):
            for f in (False,True):
                m = legal & (f0 if r else ~f0) & (col[1] if sign==1 else ~col[1]) & (f1 if f else ~f1)
                if m:
                    rows.append((r,sign,f,tuple(d for d,w in weight.items() if w & m)))
    return tuple(rows)

def grow(sig,t):
    S,F = sig
    s,f = set(),set()
    for r,c,p,ds in t:
        x = {-c*y for y in S}
        if p:
            x.update(c*y for y in F)
        z = {v+w for v in x for w in ds}
        s.update(z)
        if r:
            f.update(z)
    return (frozenset(s),frozenset(f))

def join(a,p,b):
    n = len(a)
    out = list(a)+[m << n for m in b]
    out[p] |= 1 << n
    out[n] |= 1 << p
    return tuple(out)

A = frozenset([1]),frozenset()
B = frozenset([-1]),frozenset([-1])
seed = graph(7, [(i,j) for i in (1,2,3) for j in (4,5,6) if (i,j)!=(1,4)] + [(0,1),(0,4)])
library = {}
for n in range(4,13,2):
    for a in blocks(n):
        library.setdefault(table(a),a)
assert len(library)==771

# Least total order among chains starting at this particular seed.
def extract():
    heap = [(len(seed),0,A,())]
    best = {A:len(seed)}
    serial = 0
    while heap:
        n,_,s,chain = heappop(heap)
        if n != best[s]:
            continue
        if s == B:
            return chain
        for t,b in library.items():
            n1 = n+len(b)
            if n1 > 65:
                continue
            u = grow(s,t)
            if n1 < best.get(u,66):
                serial += 1
                best[u] = n1
                heappush(heap,(n1,serial,u,chain+(b,)))
    return None

chain = extract()
assert chain is not None
lobe = seed
for b in chain:
    print("Attach old root to block vertex 1; new root is block vertex 0. Block edges:",edges(b))
    lobe = join(b,1,lobe)
print("Resulting lobe order:",len(lobe),"edges:",edges(lobe),flush=True)

# Independent: no table composition. Forbid each monochromatic wedge and
# solve for every possible black count on the actual graph with vertex 0 black.
def spectrum(a,extra=()):
    n = len(a)
    assert connected(a)
    cnf = [[1]] + list(extra)
    for i,m in enumerate(a):
        for j,k in combinations(bits(m),2):
            v = [i+1,j+1,k+1]
            cnf.extend([v,[-x for x in v]])
    lit = list(range(1,n+1))
    out = {}
    with ITotalizer(lits=lit,ubound=n,top_id=n) as b, \
         ITotalizer(lits=[-x for x in lit],ubound=n,top_id=b.top_id) as w, \
         Solver(name="g4",bootstrap_with=cnf+b.cnf.clauses+w.cnf.clauses) as sol:
        for k in range(1,n+1):
            asm = ([-b.rhs[k]] if k<n else []) + [-w.rhs[n-k]]
            if sol.solve(assumptions=asm):
                black = {x-1 for x in sol.get_model() if 1<=x<=n}
                assert len(black)==k and 0 in black
                assert all(sum((u in black)==(v in black) for u in bits(m))<=1
                           for v,m in enumerate(a))
                out[2*k-n] = sorted(black)
    return out

nbr = [v+1 for v in bits(lobe[0])]
for name,extra in [("free",[[-x] for x in nbr]),("occupied",[nbr])]:
    print("Black root",name,"exact SAT imbalance set:",sorted(spectrum(lobe,extra)),flush=True)
g = (0,)
for _ in range(3):
    g = join(g,0,lobe)
assert all(m.bit_count()==3 for m in g)
res = spectrum(g)
print("Three copies at center 0: order",len(g),"black-center spectrum",sorted(res),
      "unrestricted spectrum",sorted(set(res)|{-x for x in res}))
assert set(res)=={2,4}
print("Black vertices of a D=2 witness:",res[2])
```
