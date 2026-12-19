```python
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

H = tuple((1 << ((v-1)%6)) | (1 << ((v+1)%6)) for v in range(6))
ROOT = (1,2,3)

def paths6(g, limit):
    out = []
    def walk(p, f):
        if len(p)==6:
            if p[0]<p[-1]:
                out.append(p)
            return
        v = p[-1]
        for w in bits(g[v] & f):
            walk(p+(w,), f & ~(g[v] | (1<<v)))
            if len(out)>=limit:
                break
    for v in range(len(g)):
        walk((v,), ((1<<len(g))-1) ^ (1<<v))
        if len(out)>=limit:
            break
    return out

def remove(g,v):
    lo = (1<<v)-1
    return tuple((a&lo) | ((a>>(v+1))<<v) for i,a in enumerate(g) if i!=v)

def connected_part(g):
    s = 1
    while True:
        t = s
        for v in bits(s):
            t |= g[v]
        if t==s:
            break
        s = t
    for v in reversed(range(len(g))):
        if not (s>>v)&1:
            g = remove(g,v)
    return g

class Game:
    def __init__(self,g):
        self.N = tuple(a | (1<<v) for v,a in enumerate(g))
        self.moves = {}
        self.memo = {}
    def replies(self,D,r):
        N = self.N
        return N[r] & ~(N[D[0]] | N[D[1]] | N[D[2]])
    def tactic(self,C,r,h):
        # Input is safe. Return a winning first cop move by horizon h,
        # or None when the robber can survive through that cop turn.
        if h<=1:
            return None
        key = (C,r,h)
        if key in self.memo:
            return self.memo[key]
        if C not in self.moves:
            self.moves[C] = tuple(sorted({tuple(sorted(t)) for t in product(
                *(tuple(bits(self.N[v])) for v in C))}))
        ds = self.moves[C]
        win = None
        for D in ds:
            if not self.replies(D,r):
                win = D
                break
        if win is None and h>2:
            for D in sorted(ds,key=lambda d:self.replies(d,r).bit_count()):
                if all(self.tactic(D,t,h-1) is not None for t in bits(self.replies(D,r))):
                    win = D
                    break
        self.memo[key] = win
        return win

# Unlike a confined search, a cop may move onto any already-witnessed
# exterior vertex. A reply is required only when that move really exists.
# The same guard covers all six possible matchings of cops to destinations.
def experiment(gate, seconds):
    end = monotonic()+seconds
    S = Solver(name="cadical195")
    add = S.add_clause
    serial = 0
    def var():
        nonlocal serial
        serial += 1
        return serial
    E = {}
    n = 0
    def vertex():
        nonlocal n
        v = n
        for i in range(v):
            E[i,v] = var()
        n += 1
        return v
    def edge(a,b):
        return E[min(a,b),max(a,b)]
    for _ in range(8):
        vertex()
    for a,b in combinations(range(6),2):
        add([edge(a,b) if H[a]&(1<<b) else -edge(a,b)])
    for a in range(6):
        add([edge(a,6) if gate&(1<<a) else -edge(a,6)])
        add([-edge(a,7)])
    add([edge(6,7)])

    active = {5:var()}
    add([active[5]])
    positions = {5:ROOT}
    children = {}
    htarget = 2
    best, last_h = None, 1
    count = cuts = 0
    status = "time cutoff"
    while monotonic()<end:
        S.conf_budget(1800)
        sat = S.solve_limited()
        if sat is None:
            continue
        if not sat:
            status = "UNSAT guarded tree: uniform capture by cop turn "+str(htarget)
            break
        yes = {x for x in S.get_model() if x>0}
        g = [0]*n
        for (i,j),x in E.items():
            if x in yes:
                g[i] |= 1<<j
                g[j] |= 1<<i
        g = tuple(g)
        count += 1
        bad = paths6(g,180)
        if bad:
            for p in bad:
                add([-edge(p[a],p[b]) if b==a+1 else edge(p[a],p[b])
                     for a,b in combinations(range(6),2)])
            cuts += len(bad)
            continue
        game = Game(g)
        d = game.tactic(ROOT,5,htarget)
        if d is None:
            best,last_h = g,htarget
            print("gate",gate,"actual unrestricted survival through cop turn",
                  last_h,"order",len(g),flush=True)
            htarget += 1
            if htarget>5:
                status = "finite-witness horizon goal reached"
                break
            continue

        u,h = 5,htarget
        while (u,d) in children:
            u = children[u,d]
            assert active[u] in yes
            h -= 1
            assert h>=2
            d = game.tactic(positions[u],u,h)
            assert d is not None
        C = positions[u]
        v = vertex()
        flag = active[v] = var()
        positions[v] = d
        children[u,d] = v
        add([-flag,edge(u,v)])
        for a in set(d):
            add([-flag,-edge(a,v)])
        guards = set()
        for q in set(permutations(d)):
            if any(a!=b and a<6 and b<6 and not H[a]&(1<<b) for a,b in zip(C,q)):
                continue
            guards.add(frozenset(edge(a,b) for a,b in zip(C,q)
                                 if a!=b and not (a<6 and b<6)))
        for guard in guards:
            if not any(t<guard for t in guards):
                add([-active[u],flag]+[-x for x in guard])
        if n>=58:
            status = "role cutoff, not UNSAT"
            break
    S.delete()
    print("gate",gate,status,"target",htarget,"new roles",len(children),
          "models",count,"path cuts",cuts,flush=True)
    if best is not None:
        g = connected_part(best)
        for v in reversed(range(8,len(g))):
            a = connected_part(remove(g,v))
            if Game(a).tactic(ROOT,5,last_h) is None:
                g = a
            # Component deletion can renumber the remaining candidates.
            if len(g)<v:
                break
        changed = True
        while changed:
            changed = False
            for v in range(8,len(g)):
                a = connected_part(remove(g,v))
                if Game(a).tactic(ROOT,5,last_h) is None:
                    g,changed = a,True
                    break
        assert not paths6(g,1)
        game = Game(g)
        assert game.tactic(ROOT,5,last_h) is None
        print("Reduced explicit C6 + earlier-neighbor masks:",
              tuple(g[v]&((1<<v)-1) for v in range(6,len(g))),flush=True)
        for D in ((0,2,4),(0,1,2),(2,3,4)):
            print(" first move",D,"safe replies surviving",last_h-1,"more turns:",
                  [t for t in bits(game.replies(D,5))
                   if game.tactic(D,t,last_h-1) is None],flush=True)

for m in (42,9):
    experiment(m,103)
```
