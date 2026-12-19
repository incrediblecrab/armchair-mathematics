```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

H = tuple((1 << ((v-1)%6)) | (1 << ((v+1)%6)) for v in range(6))
root = (1,2,3)
first = ((0,2,4),(0,1,2),(2,3,4))
def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

def p6(g):
    def dfs(v,free,left):
        if not left:
            return True
        return any(dfs(w,free & ~(g[v] | (1<<v)),left-1) for w in bits(free & g[v]))
    return any(dfs(v,((1<<len(g))-1) ^ (1<<v),5) for v in range(len(g)))

def induce(g,S):
    vs = tuple(bits(S))
    return tuple(sum(1<<j for j,w in enumerate(vs) if (g[v]>>w)&1) for v in vs)

def connected(g):
    s = 1
    while True:
        t = s
        for v in bits(s):
            t |= g[v]
        if t==s:
            return s==(1<<len(g))-1
        s = t

seeds = {
    "alternating21": (42,64,244,498,1001,2028,1638,5733,15706,32729,64854,131029,228173,442323,1014603),
    "opposite24": (9,64,116,370,1002,2025,3925,7510,16153,23650,65124,73050,163692,490962,384850,2078475,4175629,8093286),
    "alternating12": (42,64,34,36,164,40),
    "opposite12": (9,64,98,164,100,40),
}
templates = {}
for name,sig in seeds.items():
    g = H
    for m in sig:
        g = append(g,m)
    templates[name] = g
for q in (6,7,8):
    crown = [(0,2),(1,3),(0,4),(1,2),(0,3),(1,4)]
    V = crown+[(0,1),(3,4)]+[p for p in combinations(range(q),2) if p not in crown+[(0,1),(3,4)]]
    templates["KG"+str(q)] = tuple(sum(1<<j for j,y in enumerate(V) if set(x).isdisjoint(y)) for x in V)

class Game:
    # Each retained template vertex represents one vertex, or four independent
    # twins, uniformly. In the latter game a safe robber sharing a fiber with
    # cops can pass: those cops cannot change copies without leaving the fiber.
    # An arriving robber always has a copy distinct from all three cops.
    def __init__(self,g,twins):
        self.g = g
        self.n = len(g)
        self.N = tuple(a | (1<<i) for i,a in enumerate(g))
        self.A = g if twins else self.N
        self.M = {}
        self.memo = {}
    def moves(self,C):
        if C not in self.M:
            self.M[C] = tuple(sorted({tuple(sorted(t)) for t in
                                      product(*(tuple(bits(self.N[v])) for v in C))}))
        return self.M[C]
    def replies(self,D,r):
        a,b,c = D
        return self.N[r] & ~(self.A[a] | self.A[b] | self.A[c])
    def win(self,C,r,h):
        if any((self.A[v]>>r)&1 for v in C):
            return True
        if h<=1:
            return False
        key = C,r,h
        if key not in self.memo:
            opts = sorted((self.replies(D,r).bit_count(),D) for D in self.moves(C))
            self.memo[key] = (opts[0][0]==0 or
                (h>2 and any(all(self.win(D,t,h-1) for t in bits(self.replies(D,r)))
                             for _,D in opts)))
        return self.memo[key]
    def ranks(self,cap=8):
        def rank(f):
            return next((h for h in range(1,cap+1) if f(h)),None)
        return [rank(lambda h:self.win(root,5,h))] + [
            rank(lambda h:h>=2 and all(self.win(D,t,h-1) for t in bits(self.replies(D,5))))
            for D in first]

# Over all induced subgraphs retaining the eight witnesses, test exactly
# whether some graph survives h cop turns. SAT ranges over the retained
# vertices. Obligations on losing moves are added lazily, but include EVERY
# possible reply, and are guarded by the presence of the destination triple.
def subset_search(g,twins,h,seconds):
    end = monotonic()+seconds
    game = Game(g,twins)
    n = len(g)
    S = Solver(name="cadical195")
    serial = n
    states = {}
    def state(C,r,j):
        nonlocal serial
        k = C,r,j
        if k not in states:
            serial += 1
            states[k] = serial
            S.add_clause([-serial,r+1])
        return states[k]
    for v in range(8):
        S.add_clause([v+1])
    S.add_clause([state(root,5,h)])
    obligations = set()
    count = 0
    try:
        while monotonic()<end:
            S.conf_budget(1800)
            res = S.solve_limited()
            if res is None:
                continue
            if not res:
                return "UNSAT",count,len(obligations),None
            count += 1
            yes = {v for v in S.get_model() if v>0}
            U = sum(1<<v for v in range(n) if v+1 in yes)
            comp = 1
            while True:
                a = comp
                for v in bits(comp):
                    a |= g[v] & U
                if a==comp:
                    break
                comp = a
            if comp!=U:
                # A selected disconnected component cannot supply any actual
                # play; require a crossing vertex or deselect its representative.
                other = U & ~comp
                boundary = 0
                for v in bits(comp):
                    boundary |= g[v]
                S.add_clause([-(next(bits(other))+1)]+[v+1 for v in bits(boundary & ~comp)])
                continue
            new = 0
            active = sorted(((j,C,r,x) for (C,r,j),x in states.items() if x in yes))
            for j,C,r,x in active:
                for D in game.moves(C):
                    if any(not (U>>v)&1 for v in D):
                        continue
                    mask = game.replies(D,r)
                    if j==2:
                        if mask & U:
                            continue
                        clause = [t+1 for t in bits(mask)]
                    else:
                        if any(states.get((D,t,j-1)) in yes for t in bits(mask & U)):
                            continue
                        clause = [state(D,t,j-1) for t in bits(mask)]
                    key = (x,D)
                    assert key not in obligations
                    obligations.add(key)
                    S.add_clause([-x]+[-(v+1) for v in set(D)]+clause)
                    new += 1
            if not new:
                k = induce(g,U)
                assert connected(k) and not Game(k,twins).win(root,5,h)
                return "SAT",count,len(obligations),U
        return "UNKNOWN",count,len(obligations),None
    finally:
        S.delete()

for name,g in templates.items():
    assert not p6(g) and connected(g) and tuple(a&63 for a in g[:6])==H
    assert any((g[v]&63)==0 for v in (6,7))
    print(name,"full-template unrestricted root/pincer/left/right, singleton and four-twin fibers:",
          [Game(g,t).ranks(6) for t in (False,True)],flush=True)

deadline = monotonic()+185
for name in ("alternating21","opposite24","KG7","KG8","alternating12","opposite12","KG6"):
    for twin in (True,False):
        for h in (3,4,5):
            if monotonic()>=deadline:
                break
            g = templates[name]
            status,models,cuts,U = subset_search(g,twin,h,min(14,deadline-monotonic()))
            print(name,"fiber",4 if twin else 1,"survive through",h,status,
                  "models / guarded cop moves",models,cuts,flush=True)
            if U is None:
                break
            # Recheck on the single concrete graph after greedy shrinking.
            for v in reversed(range(8,len(g))):
                if (U>>v)&1:
                    a = induce(g,U ^ (1<<v))
                    if connected(a) and not Game(a,twin).win(root,5,h):
                        U ^= 1<<v
            k = induce(g,U)
            assert not p6(k)
            print("  retained template IDs",tuple(bits(U)),"reduced earlier-neighbor masks",
                  tuple(k[v]&((1<<v)-1) for v in range(6,len(k))),
                  "root/pincer/L/R ranks (None means >7 only)",Game(k,twin).ranks(7),flush=True)
```
