```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
import numpy as np

T = list(combinations(range(1,10),3))
B = [1 << i for i in range(84)]
U = (1 << 84)-1
L = [sum(1 << x for x in t) for t in T]
N = [sum(B[j] for j in range(84) if not l & L[j]) for l in L]
D = [N[i] | B[i] for i in range(84)]
reps = [(0,64,25,38,55,82),(0,64,4,52,21,80),(0,64,4,52,2,80),
        (0,64,4,52,18,72),(0,64,4,49,23,72),(0,64,25,28,18,72),
        (0,64,4,52,2,72),(0,64,4,52,21,71),(0,64,4,52,18,71),
        (0,64,25,28,18,71),(0,64,4,49,3,71),(0,64,4,49,3,65)]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(p):
    return sum(B[i] for i in p)
def hood(h):
    x = 0
    for v in bits(h):
        x |= N[v]
    return x
def connected_from(root,h):
    reached = frontier = root & h
    while frontier:
        frontier = hood(frontier) & h & ~reached
        reached |= frontier
    return reached

# Independent path verifier: a new endpoint must be fresh and adjacent
# to exactly its immediate predecessor among all vertices on the path.
def find_p6(h):
    def go(path,used):
        if len(path)==6:
            return path
        for w in bits(N[path[-1]] & h & ~used):
            if N[w] & used == B[path[-1]]:
                q = go(path+(w,),used|B[w])
                if q is not None:
                    return q
    for v in bits(h):
        q = go((v,),B[v])
        if q is not None:
            return q

def holes(h):
    def go(s,v,free,z,k,first):
        cand = free & N[v]
        if k>=3:
            for w in bits(cand & N[s] & ~((B[first]<<1)-1)):
                yield z | B[w]
        if k<5:
            for w in bits(cand & ~N[s]):
                yield from go(s,w,free & ~D[v] & ~B[w],z|B[w],k+1,first)
    for s in bits(h):
        higher = h & ~((B[s]<<1)-1)
        for v in bits(higher & N[s]):
            yield from go(s,v,higher & ~B[v],B[s]|B[v],2,v)

def rule(clauses):
    tab = {}
    for h in clauses:
        for i in bits(h):
            z = h ^ B[i]
            tab[z] = tab.get(z,0) | B[i]
    @lru_cache(65536)
    def ban(z):
        ans = 0
        sub = z
        while sub:
            ans |= tab.get(sub,0)
            sub = (sub-1)&z
        return ans
    return ban

def p6clauses(root,d):
    ext = d & ~root
    clauses = set()
    for t in range(2,7):
        ban = rule(clauses)
        found = set()
        def visit(s,v,free,z,depth,k):
            opts = free & N[v] & ~ban(z)
            if k==t:
                opts &= root
            if depth-k==6-t:
                opts &= ext
            if depth==5:
                opts &= ~((B[s]<<1)-1)
                if opts & root:
                    found.add(z)
                for w in bits(opts & ext):
                    found.add(z | B[w])
                return
            for w in bits(opts):
                e = B[w] & ext
                visit(s,w,free & ~D[v] & ~B[w],z|e,depth+1,k+bool(e))
        for s in bits(ext if t==6 else d):
            e = B[s] & ext
            visit(s,s,d & ~B[s],e,1,int(bool(e)))
        assert all(h.bit_count()==t for h in found)
        clauses.update(found)
        ban.cache_clear()
    return clauses

def game(G):
    v = list(bits(G))
    n = len(v)
    adj = np.array([[bool(D[i]&B[j]) for j in v] for i in v])
    near = [np.flatnonzero(row) for row in adj]
    S = ~(adj[:,None,None,:] | adj[None,:,None,:] | adj[None,None,:,:])
    ix = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
    counts = [int(S[ix].sum())]
    while True:
        Z = np.empty_like(S)
        for r,q in enumerate(near):
            Z[...,r] = S[...,q].any(axis=-1)
        for axis in range(3):
            X = Z.swapaxes(0,axis)
            Y = np.empty_like(X)
            for i,q in enumerate(near):
                Y[i] = X[q].all(axis=0)
            Z = Y.swapaxes(0,axis)
        H = S & Z
        counts.append(int(H[ix].sum()))
        if counts[-1]==counts[-2]:
            return bool(H[ix].any(axis=-1).all()),counts
        S = H

def search(idx,seconds):
    start = monotonic()
    p = reps[idx]
    root = mask(p)
    assert list(holes(root))==[root]
    d = root | mask(i for i in bits(U & ~root) if find_p6(root|B[i]) is None)
    ext = d & ~root
    bad = p6clauses(root,d)
    expected = [366,659,1569,1923,1119,2688,1896,1135,2670,5172,2585,9528]
    assert len(bad)==expected[idx],(idx,len(bad))
    ban = rule(bad)
    @lru_cache(65536)
    def compatible(z):
        forbidden = ban(z)
        return not (forbidden & z or z & ~connected_from(root,d & ~forbidden))
    stat = Counter()
    winsizes = Counter()
    first = None
    with Solver(name="cadical195") as sat:
        for h in sorted(bad):
            sat.add_clause([-i-1 for i in bits(h)])
        for i in p:
            sat.add_clause([i+1])
        newvar = 84
        def fresh():
            nonlocal newvar
            newvar += 1
            return newvar
        # A selected vertex must be reachable from the rim in <=4 edges
        # (a longer shortest path contains an induced P6).
        touch = hood(root) & ext
        prev = {v:v+1 for v in bits(touch)}
        for distance in (2,3,4):
            curr = {v:v+1 for v in bits(touch)}
            for v in bits(ext & ~touch):
                pred = [prev[j] for j in bits(N[v] & ext) if j in prev]
                if not pred:
                    continue
                q = v+1 if distance==4 else fresh()
                if q != v+1:
                    sat.add_clause([-q,v+1])
                sat.add_clause([-q]+pred)
                curr[v] = q
            prev = curr
        for v in bits(ext):
            if v not in prev:
                sat.add_clause([-v-1])
        aux = {}
        def witness(z):
            if z not in aux:
                y = fresh()
                aux[z] = y
                for i in bits(z):
                    sat.add_clause([-y,i+1])
            return aux[z]
        enforced = set()
        def paircut(i,j):
            enforced.add((min(i,j),max(i,j)))
            z = (B[i]|B[j]) & ext
            opts = set()
            avail = d & ~(D[i]|D[j]|ban(z))
            for h in holes(avail):
                e = h & ext
                if compatible(e|z):
                    opts.add(e)
            if 0 not in opts:
                minimal = []
                for h in sorted(opts,key=lambda x:(x.bit_count(),x)):
                    if not any((e & h)==e for e in minimal):
                        minimal.append(h)
                sat.add_clause([-i-1,-j-1]+[witness(e) for e in minimal])
            return len(opts)
        paircounts = [paircut(i,j) for i,j in combinations(sorted(p),2)]
        rootonly = sat.solve()
        if rootonly:
            for i,j,k in combinations(bits(d),3):
                safe = d & ~(D[i]|D[j]|D[k])
                if not safe & root:
                    sat.add_clause([-i-1,-j-1,-k-1]+[w+1 for w in bits(safe)])
        while monotonic()-start < seconds:
            if not sat.solve():
                stat["exhausted"] = 1
                break
            model = set(sat.get_model())
            G = mask(i for i in bits(d) if i+1 in model)
            assert connected_from(root,G)==G and find_p6(G) is None
            stat["connected_models"] += 1
            failed = []
            for i,j in combinations(bits(G),2):
                if (i,j) not in enforced and next(holes(G & ~(D[i]|D[j])),None) is None:
                    failed.append(((d & ~(D[i]|D[j])).bit_count(),i,j))
            if failed:
                for _,i,j in sorted(failed)[:4]:
                    paircut(i,j)
                continue
            stat["games"] += 1
            evades,counts = game(G)
            if first is None:
                first = (list(bits(G)),counts)
            if evades:
                print("HIT root",idx,"family",[T[i] for i in bits(G)],"counts",counts,flush=True)
                return True
            winsizes[G.bit_count()] += 1
            sat.add_clause([(-i-1 if G & B[i] else i+1) for i in bits(ext)])
    print("root",idx,"domain",d.bit_count(),"bad",len(bad),"rim-pair option range",
          (min(paircounts),max(paircounts)),"rim-only SAT",rootonly,"search",dict(stat),
          "enforced pairs",len(enforced),"game sizes",dict(winsizes),"first",first,
          "seconds",round(monotonic()-start,2),flush=True)
    ban.cache_clear()
    compatible.cache_clear()
    return False

for idx in range(12):
    if search(idx,18):
        break
```
