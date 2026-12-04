```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = "s a1 a2 p a3 a4 x a5 c1 y b4 z b5 c2 b3 b2 b1 T".split()
base = dict(zip(V, map(tuple, [
    ["a1","a2"], ["a3"], ["p","a4"], ["a3"], ["x"], ["x"],
    ["a5","b4"], ["c1"], ["y","b4"], ["b3"], ["z"], ["b5","b1","b2"],
    ["c2"], ["b3","b2"], ["b1"], ["T"], ["T"], []
])))
# T is the self-loop sink; stop on its first visit.
P = [s.split() for s in ("s a1 a3 x", "s a2 p a3 x", "s a2 a4 x")]
R = [s.split() for s in ("x a5 c1", "x b4 z b5 c2")]
A = ("c1","c2")
moves = [("y","b3"), ("y","b2"), ("b4","b2")]
pairs = list(combinations(range(3), 2))
protected = {e for r in R for e in zip(r,r[1:])}
bit = {v:1 << i for i,v in enumerate(V)}
def vm(path):
    return sum(bit[v] for v in set(path))

def variants():
    yield "base", None, base
    post = V[V.index("x")+1:]
    for u in post:
        if u in A: continue
        reachable_back = {u}
        for v in reversed(V):
            if any(w in reachable_back for w in base[v]): reachable_back.add(v)
        for old in base[u]:
            if (u,old) in protected: continue
            for w in post:
                if w == old or w in reachable_back: continue
                G = base.copy()
                G[u] = tuple(dict.fromkeys(w if t == old else t for t in base[u]))
                kind = ("fixed-order" if V.index(u)<V.index(w) else "other-DAG-order")
                if w in base[u]: kind += "/coalesced"
                yield kind, (u,old,w), G

def replay(G, colors, n=4):
    col = {v:sum(1<<j for j,f in enumerate(colors) if v in f) for v in V}
    full = (1<<n)-1
    def mask(path):
        m = 0
        for v in path: m |= col[v]
        return m
    @lru_cache(None)
    def game(v,m,i):
        m |= col[v]
        if v == "T": return m == full
        if v in A and i != -1: return game(moves[i][A.index(v)],m,i)
        vals = [game(w,m,i) for w in G[v]]
        return all(vals) if v in A else any(vals)
    wins = not any(game("x",mask(p),i) for i,p in enumerate(P))
    forced, replies = [], {}
    def eve_tree(v,m):
        m |= col[v]
        if m == full: return [v]
        if v in A: return [v, {w:eve_tree(w,m) for w in G[v]}]
        w = next(w for w in G[v] if game(w,m,-1))
        return [v] + eve_tree(w,m)
    for i,p in enumerate(P):
        row = []
        for j,r in enumerate(R):
            m = mask(p+r[1:])
            u = A[j]
            wrong, = set(G[u]) - {moves[i][j]}
            b = game(wrong,m,-1)
            row.append(b)
            if b: replies[i+1,u] = eve_tree(wrong,m)
        forced.append(row)
    sep = tuple(any(moves[i][j]!=moves[h][j] and forced[i][j] and forced[h][j]
                    for j in range(2)) for i,h in pairs)
    return wins, forced, sep, replies

orig = [(f"a{i}",f"b{i}") for i in range(1,6)]
assert replay(base,orig,5)[:3] == (True, [[True,True]]*3, (True,True,True))

class Search:
    def __init__(self,G):
        pool = IDPool()
        new = pool.id
        F = []
        lab = {(v,c):new() for v in V for c in range(4)}
        self.lab = lab
        for v in V:
            for c,d in combinations(range(4),2):
                F.append([-lab[v,c],-lab[v,d]])
        for c in range(4):
            xs = [lab[v,c] for v in V]
            F.append(xs)
            F.extend(CardEnc.atmost(xs,2,vpool=pool,encoding=EncType.seqcounter).clauses)
            if c:
                for i,v in enumerate(V):
                    F.append([-lab[v,c]]+[lab[t,c-1] for t in V[:i]])
        @lru_cache(None)
        def OR(xs):
            if len(xs)==1: return xs[0]
            y = new()
            F.append([-y,*xs])
            F.extend([y,-x] for x in xs)
            return y
        def disj(xs): return OR(tuple(sorted(set(xs))))
        def conj(xs): return -disj([-x for x in xs])
        @lru_cache(None)
        def leaf(m):
            return conj([disj([lab[v,c] for v in V if bit[v]&m]) for c in range(4)])
        @lru_cache(None)
        def game(v,m,i):
            m |= bit[v]
            if v=="T": return leaf(m)
            if v in A and i!=-1: return game(moves[i][A.index(v)],m,i)
            xs = [game(w,m,i) for w in G[v]]
            return conj(xs) if v in A else disj(xs)
        f = {}
        for i,p in enumerate(P):
            F.append([-game("x",vm(p),i)])
            for j,r in enumerate(R):
                wrong, = set(G[A[j]])-{moves[i][j]}
                f[i,j] = game(wrong,vm(p+r[1:]),-1)
        self.sep = [disj([conj([f[i,j],f[h,j]]) for j in range(2)
                          if moves[i][j]!=moves[h][j]]) for i,h in pairs]
        self.s = Solver(name="g4", bootstrap_with=F)

    def query(self,pat):
        if not self.s.solve(assumptions=[x if b else -x for x,b in zip(self.sep,pat)]):
            return None
        pos = set(self.s.get_model())
        return [[v for v in V if self.lab[v,c] in pos] for c in range(4)]

from itertools import product
patterns = sorted(product((False,True),repeat=3), key=lambda p:(sum(p),p), reverse=True)
def sig(p): return "".join(str(int(b)) for b in p)
hist = Counter()
by_kind = Counter()
best = {}
full_count = 0
for idx,(kind,edit,G) in enumerate(variants()):
    h = Search(G)
    realized = []
    for pat in patterns:
        colors = h.query(pat)
        if colors is None: continue
        win,fr,sp,rep = replay(G,colors)
        assert win and sp==pat and all(1<=len(f)<=2 for f in colors)
        realized.append(sig(pat))
        if sum(pat)>best.get(kind,(-1,))[0]:
            best[kind]=(sum(pat),edit,colors,fr,sig(pat))
        if sum(pat)==3:
            full_count += 1
            if full_count==1:
                print("TRIANGLE",edit,"targets",colors,"opposite-move replies",rep,flush=True)
    h.s.delete()
    hist[tuple(realized)] += 1
    by_kind[kind,tuple(realized)] += 1
    if edit is None:
        print("BASE: achievable exact separation masks in order (12,13,23):",realized,
              "best witness:",best.get(kind),flush=True)
    if idx and idx%10==0: print("finished graphs:",idx+1,flush=True)
print("ADJACENCY",base)
print("GRAPH COUNTS BY EXACT SPECTRUM",dict(hist))
print("BROKEN DOWN BY EDIT KIND",dict(by_kind))
print("BEST WITNESSES",best)
print("GRAPHS WITH A TRIANGLE",full_count,"OUT OF",sum(hist.values()))
```
