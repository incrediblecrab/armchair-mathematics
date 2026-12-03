```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bm(vs):
    return sum(1 << v for v in set(vs))

def rotate(t, s):
    return ((t << s) | (t >> (6-s))) & 63

def induced_paths(A, active, limit=500):
    found = []
    def walk(v, free, path):
        if len(path)==6:
            if path[0] < v:
                found.append(path)
            return
        for w in bits(A[v] & free):
            walk(w,free & ~A[v],path+(w,))
            if len(found)>=limit:
                break
    for v in bits(active):
        walk(v,active ^ (1<<v),(v,))
        if len(found)>=limit:
            break
    return found

def holes(A, active):
    def walk(path, used):
        v = path[-1]
        cand = A[v] & active & ~used & ~((1<<(path[0]+1))-1)
        if len(path)==5:
            cand &= A[path[0]]
        for u in path[int(len(path)==5):-1]:
            cand &= ~A[u]
        for w in bits(cand):
            if len(path)==5:
                if path[1] < w:
                    yield path+(w,)
            else:
                yield from walk(path+(w,),used | 1<<w)
    for v in bits(active):
        yield from walk((v,),1<<v)

C = list(combinations_with_replacement(range(6),3))
ci = {c:i for i,c in enumerate(C)}
M = [tuple({ci[tuple(sorted(d))] for d in product(*[
    [(v-1)%6,v,(v+1)%6] for v in c])}) for c in C]

def calc(A, active, p):
    def near(x):
        z = x
        for v in bits(x):
            z |= A[v]
        return z
    S = [active & ~near(bm(p[v] for v in c)) for c in C]
    layers = []
    while True:
        layers.append(sum(x.bit_count() for x in S))
        if not all(S):
            return len(layers),layers
        R = [near(x) for x in S]
        N = []
        for x,moves in zip(S,M):
            for j in moves:
                x &= R[j]
                if not x:
                    break
            N.append(x)
        if N==S:
            return 0,layers
        S = N

rim = tuple(range(6))
def find(all_swaps, step, seconds):
    t0 = monotonic()
    # Optional vertices, one per type. The no-swap palette forbids a
    # replacement for one rim vertex while the other five stay fixed.
    swaps = {rotate(t,s) for t in (5,7) for s in rim}
    T = [t for t in range(1,64) if t.bit_count() in (2,3)
         and t not in {rotate(3,s) for s in rim} and (all_swaps or t not in swaps)]
    n = 6+len(T)
    V = range(n)
    out = range(6,n)
    rot = [[(v+s)%6 if v<6 else 6+T.index(rotate(T[v-6],s)) for v in V]
           for s in range(0,6,step)]
    ids = IDPool()
    one = ids.id("one")
    assert one==1
    sol = Solver(name='g4', bootstrap_with=[[one]])
    def add(ls):
        a = set(ls)
        if 1 not in a and not any(-l in a for l in a):
            sol.add_clause(list(a-{-1}))
    def pres(v):
        return 1 if v<6 else ids.id(("v",min(f[v] for f in rot)))
    def edge(v,w):
        if w<v:
            v,w = w,v
        if v==w:
            return 1  # Closed adjacency for game clauses.
        if w<6:
            return 1 if (v-w)%6 in (1,5) else -1
        if v<6:
            return 1 if T[w-6] & (1<<v) else -1
        return ids.id(("e",min(tuple(sorted((f[v],f[w]))) for f in rot)))
    P = [pres(v) for v in V]
    E = [[edge(v,w) for w in V] for v in V]
    for v,w in combinations(out,2):
        add([-E[v][w],P[v]])
        add([-E[v][w],P[w]])
    def canon(p):
        return min(tuple(sorted(f[v] for v in p)) for f in rot)
    seen = set()
    def register(p):
        seen.add(canon(p))
        # An induced cycle that is not dominating automatically admits
        # stationary evasion; hence it is sound to require evasion on
        # *every* induced C6, conditional only on this cyclic order.
        guard = [-P[v] for v in p]
        for i,j in combinations(rim,2):
            guard.append(-E[p[i]][p[j]] if (i-j)%6 in (1,5) else E[p[i]][p[j]])
        W = []
        for c in C:
            row = {}
            for r in V:
                threats = {E[p[v]][r] for v in c}
                if 1 in threats:
                    continue
                w = ids.id()
                row[r] = w
                add([-w,P[r]])
                for e in threats:
                    add([-w,-e])
            W.append(row)
            add(guard+list(row.values()))
        for j,win in enumerate(W):
            incoming = [i for i in range(len(C)) if j in M[i]]
            for r in V:
                demands = [W[i][r] for i in incoming if r in W[i]]
                if not demands:
                    continue
                opts = []
                for s,w in win.items():
                    e = E[r][s]
                    if e==-1:
                        continue
                    if e==1:
                        opts.append(w)
                    else:
                        y = ids.id()
                        add([-y,e])
                        add([-y,w])
                        opts.append(y)
                for w in demands:
                    add([-w]+opts)
    # P6 clauses over the entire induced six-set, never just along its path.
    def cut(path):
        c = [-P[v] for v in path]
        for i,j in combinations(rim,2):
            e = E[path[i]][path[j]]
            c.append(-e if j==i+1 else e)
        add(c)
    for v,w in combinations(out,2):
        active = 63 | 1<<v | 1<<w
        for ext_edge in (False,True):
            A = [0]*n
            for a,b in combinations(bits(active),2):
                if (E[a][b]==1 if a<6 else ext_edge):
                    A[a] |= 1<<b
                    A[b] |= 1<<a
            for path in induced_paths(A,active,1):
                cut(path)
    register(rim)
    rounds = cuts = 0
    print("search",len(T),"types, rotation step",step,flush=True)
    try:
        while monotonic()-t0 < seconds:
            sol.conf_budget(3000)
            sat = sol.solve_limited()
            if sat is None:
                continue
            if not sat:
                print("UNSAT under palette, symmetry and multiplicity restrictions;",
                      rounds,"models,",cuts,"path cuts,",len(seen),"cycle encodings",flush=True)
                return
            rounds += 1
            model = set(sol.get_model())
            active = bm(v for v in V if P[v] in model)
            A = [bm(w for w in bits(active) if w!=v and E[v][w] in model)
                 if active & 1<<v else 0 for v in V]
            bad = induced_paths(A,active,500)
            if bad:
                for p in bad:
                    cut(p)
                cuts += len(bad)
                continue
            allholes = list(holes(A,active))
            badholes = []
            for p in allholes:
                h,_ = calc(A,active,p)
                if h:
                    badholes.append((h,p))
            if not badholes:
                print("FOUND all-rims evasion; order, holes, cuts:",
                      active.bit_count(),len(allholes),cuts)
                print("masks:",[hex(T[v-6]) for v in bits(active & ~63)])
                print("exterior nonedges:",[(hex(T[v-6]),hex(T[w-6]))
                      for v,w in combinations(bits(active & ~63),2) if not A[v] & 1<<w])
                print("designated layers:",calc(A,active,rim))
                return
            added = 0
            for h,p in sorted(badholes):
                if canon(p) not in seen:
                    register(p)
                    added += 1
                if added==2:
                    break
            assert added
        print("budget reached (not an exclusion);",rounds,"models,",cuts,
              "path cuts,",len(seen),"cycle encodings",flush=True)
    finally:
        sol.delete()

find(False,1,30)
find(False,6,48)
find(True,1,55)
find(True,2,65)
```
