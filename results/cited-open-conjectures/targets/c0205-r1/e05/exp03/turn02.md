```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

seed = (394,457,56,387,97,22,52,84,100)
O, W, V = tuple(range(9)), tuple(range(9,15)), tuple(range(15))
E = tuple((u,v) for u in O for v in O if seed[u] >> v & 1)
F = (1 << 15) - 1
deletions = [sum(1 << v for v in s) for k in range(3) for s in combinations(V,k)]
assert len(E) == 31 and len(deletions) == 121

def reach(g,u,live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        new = g[b.bit_length()-1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def transpose(g):
    return [sum(1 << u for u in V if g[u] >> v & 1) for v in V]

def failure_cuts(g):
    r = transpose(g)
    for s in deletions:
        live = F ^ s
        root = (live & -live).bit_length()-1
        left = reach(g,root,live)
        if left != live:
            yield left,live ^ left
        else:
            right = reach(r,root,live)
            if right != live:
                yield live ^ right,right

def sep(g,u,v):
    h = g.copy()
    h[u] ^= 1 << v
    for s in deletions:
        if not (s >> u & 1 or s >> v & 1) and not reach(h,u,F^s) >> v & 1:
            return tuple(i for i in V if s >> i & 1)
    return None

class Formula:
    def __init__(self):
        self.n = 0
        self.c = []
    def new(self):
        self.n += 1
        return self.n
    def add(self,*lits):
        self.c.append(list(lits))
    def one(self,x):
        self.add(*x)
        for a,b in combinations(x,2):
            self.add(-a,-b)
    def equ_or(self,p,x):
        self.add(-p,*x)
        for q in x:
            self.add(-q,p)

@lru_cache(None)
def oldcuts():
    res = []
    for z in [0]+[1 << u for u in O]:
        t = 2-z.bit_count()
        avail = 511^z
        l = avail
        while l:
            r = avail^l
            if r:
                cross = tuple(i for i,(u,v) in enumerate(E) if l >> u & 1 and r >> v & 1)
                if (len(cross) <= 3*t and
                    all(sum(E[i][0]==u for i in cross) <= t for u in O) and
                    all(sum(E[i][1]==v for i in cross) <= t for v in O)):
                    res.append((l,z,r,cross))
            l = (l-1)&avail
    return res

# Exactly six repair patterns up to arbitrary permutations of the six new vertices.
# In each orbit the new->new pairs are interchangeable, so order their tail triples
# by the least seed-arc index assigned to each.
patterns = []
for e in [(7,8),(8,7)]:
    patterns.append(((e,(9,10),(11,12),(13,14)),(9,11,13)))
for e in [(7,9),(9,7)]:
    for f in [(8,10),(10,8)]:
        patterns.append(((e,f,(11,12),(13,14)),(11,13)))

def build(P,free_tails):
    f = Formula()
    X = {(i,w):f.new() for i in range(len(E)) for w in W}
    A = {e:f.new() for e in E}
    for i,e in enumerate(E):
        f.one([A[e]]+[X[i,w] for w in W])
    for w in W:
        for u in O:
            for tail in (True,False):
                a = (u,w) if tail else (w,u)
                ids = [X[i,w] for i,e in enumerate(E) if e[0 if tail else 1]==u]
                A[a] = f.new()
                f.equ_or(A[a],ids)
                for x,y in combinations(ids,2):
                    f.add(-x,-y)
        legs = [A[u,w] for u in O]
        for c in combinations(legs,4):
            f.add(*[-p for p in c])
        for c in combinations(legs,7):
            f.add(*c)
    for a,b in zip(free_tails,free_tails[1:]):
        for i in range(len(E)):
            f.add(-X[i,b],*[X[j,a] for j in range(i)])
    for e in P:
        if e in A:
            f.add(-A[e])

    sizes = []
    for tail,head in P:
        L,Z,R = ([f.new() for _ in V] for j in range(3))
        for u in V:
            f.one([L[u],Z[u],R[u]])
        f.add(L[tail])
        f.add(R[head])
        for a,b,c in combinations(Z,3):
            f.add(-a,-b,-c)
        for u in V:
            f.add(*(Z[:u]+Z[u+1:]))
        for (u,v),p in A.items():
            f.add(-p,-L[u],-R[v])
        for u,v in P:
            if (u,v)!=(tail,head):
                f.add(-L[u],-R[v])

        # Enumerate old sides of the witness. At least one new vertex must
        # be deleted. Each old crossing arc must use a deleted routing vertex.
        opts = []
        for l,z,r,cross in oldcuts():
            if tail in O and not l >> tail & 1 or head in O and not r >> head & 1:
                continue
            if tail in W and (l|z).bit_count()<3 or head in W and (r|z).bit_count()<3:
                continue
            if any(u in O and v in O and (u,v)!=(tail,head) and
                   l >> u & 1 and r >> v & 1 for u,v in P):
                continue
            p = f.new()
            opts.append(p)
            for u in O:
                f.add(-p,(L if l >> u & 1 else Z if z >> u & 1 else R)[u])
            for i in cross:
                f.add(-p,-A[E[i]])
                for w in W:
                    f.add(-p,-X[i,w],Z[w])
        f.add(*opts)
        sizes.append(len(opts))
    return f,X,A,sizes

print("old cut sides before fixing repair endpoints:",len(oldcuts()),flush=True)
for P,free in patterns:
    f,X,A,sizes = build(P,free)
    print("orbit",P,"old-side options",sizes,"CNF",f.n,len(f.c),flush=True)
    t0 = monotonic()
    with Glucose4(bootstrap_with=f.c) as sol:
        timer = Timer(36,sol.interrupt)
        timer.start()
        cuts = set()
        rounds = 0
        try:
            while True:
                result = sol.solve_limited(expect_interrupt=True)
                if result is not True:
                    print("status","UNSAT" if result is False else "budget",
                          "connectivity cuts",len(cuts),"models rejected",rounds,
                          "seconds",round(monotonic()-t0,2),flush=True)
                    break
                m = set(x for x in sol.get_model() if x>0)
                triples = tuple(tuple(E[i] for i in range(len(E)) if X[i,w] in m) for w in W)
                g = list(seed)+[0]*6
                for w,T in zip(W,triples):
                    assert len(T)==len({u for u,v in T})==len({v for u,v in T})==3
                    for u,v in T:
                        assert g[u] >> v & 1
                        g[u] ^= 1 << v
                        g[u] |= 1 << w
                        g[w] |= 1 << v
                assert all(bool(g[u]>>v&1)==(p in m) for (u,v),p in A.items())
                for u,v in P:
                    assert not g[u]>>v&1
                    g[u] |= 1 << v
                bad = list(failure_cuts(g))
                if bad:
                    rounds += 1
                    added = False
                    for l,r in bad:
                        assert not any(l>>u&1 and r>>v&1 for u,v in P)
                        cl = tuple(p for (u,v),p in A.items() if l>>u&1 and r>>v&1)
                        if cl not in cuts:
                            sol.add_clause(list(cl))
                            cuts.add(cl)
                            added = True
                    assert added
                    continue
                rev = transpose(g)
                assert all((g[u].bit_count(),rev[u].bit_count())!=(3,3) for u in V)
                repair_seps = {e:sep(g,*e) for e in P}
                assert all(s is not None for s in repair_seps.values())
                heavy = {(u,v):sep(g,u,v) for u in V for v in V if
                         g[u]>>v&1 and g[u].bit_count()>3 and rev[v].bit_count()>3}
                removable = [e for e,s in heavy.items() if s is None]
                print("FOUR CRITICAL, 121/121, removable count",len(removable),
                      "masks",g,"triples",triples,"repair separators",repair_seps,
                      "heavy separators (None=removable)",heavy,flush=True)
                if not removable:
                    print("HIT: all arc separators",
                          {(u,v):sep(g,u,v) for u in V for v in V if g[u]>>v&1},flush=True)
                break
        finally:
            timer.cancel()
            timer.join()
```
