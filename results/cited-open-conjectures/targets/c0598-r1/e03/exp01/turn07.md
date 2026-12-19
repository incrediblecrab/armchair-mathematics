```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

# Try to reduce the certificate to just two rules: an immediately fatal
# cop move, or a move all of whose old replies have immediately fatal moves.
# No fixed-point inference, forced-old-state propagation, or SAT solver.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def seed(k):
    E = [(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(4,5),(4,6),(4,7)]
    E += [e for j,e in enumerate(((5,6),(5,7),(6,7))) if k>>j&1]
    g = [0]*8
    for u,v in E:
        g[u] |= 1<<v
        g[v] |= 1<<u
    return tuple(g)

p4 = tuple(combinations(range(4),2))
p5 = tuple(combinations(range(5),2))
bad4,bad5 = {},{}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e = {tuple(sorted(t)) for t in zip(p,p[1:])}
    code = lambda ps: sum((v in e)<<j for j,v in enumerate(ps))
    proj = lambda n,v: sum(((i,v) in e)<<i for i in range(n))
    bad4.setdefault((code(p4),proj(4,4)),set()).add((proj(4,5),int((4,5) in e)))
    bad5.setdefault(code(p5),set()).add(proj(5,5))
def sub(g,s,p):
    return sum((g[s[i]]>>s[j]&1)<<k for k,(i,j) in enumerate(p))

class Types:
    def __init__(self,g,X):
        self.g,self.X = g,X
        self.U = (1<<len(X))-1
        self.P = [int.from_bytes(np.packbits((X>>i&1).astype(np.uint8),
                  bitorder='little').tobytes(),'little') for i in range(len(g))]
        self.Q = [self.U^t for t in self.P]
        self.fours = None
    def child(self,m):
        n = len(self.g)
        P,Q = self.P,self.Q
        if self.fours is None:
            self.fours = [(s,sub(self.g,s,p4)) for s in combinations(range(n),4)]
        ban = [0,0]
        for (a,b,c,d),code in self.fours:
            i = (m>>a&1)|((m>>b&1)<<1)|((m>>c&1)<<2)|((m>>d&1)<<3)
            for j,h in bad4.get((code,i),()):
                ban[h] |= (P if j&1 else Q)[a] & (P if j&2 else Q)[b] & (P if j&4 else Q)[c] & (P if j&8 else Q)[d]
        def select(b):
            data = (self.U^b).to_bytes((len(self.X)+7)//8,'little')
            return self.X[np.unpackbits(np.frombuffer(data,dtype=np.uint8),
                                        bitorder='little',count=len(self.X)).view(np.bool_)]
        Y = np.concatenate((select(ban[0]),select(ban[1])|(1<<n)))
        g = tuple(t|((m>>i&1)<<n) for i,t in enumerate(self.g))+(m,)
        return Types(g,Y)

initial = (((0,1,2),4),((1,2,3),5),((0,2,3),6),((0,1,3),7))
class Timeout(Exception): pass
def run(k):
    begin = monotonic()
    stats = Counter()
    example = {}
    def visit(F,W):
        n = len(F.g)
        if monotonic()-begin > (70 if k in (2,7) else 25): raise Timeout
        if n>23 or len(F.X)>180000:
            stats[n,'cutoff'] += 1
            return
        N = [v|1<<i for i,v in enumerate(F.g)]
        @lru_cache(None)
        def moves(C):
            return sorted({tuple(sorted(t)) for t in product(*(bits(N[i]) for i in C))})
        @lru_cache(None)
        def outside(D):
            a,b,c = D
            return F.Q[a]&F.Q[b]&F.Q[c]
        @lru_cache(None)
        def safe(D):
            a,b,c = D
            return ((1<<n)-1)&~(N[a]|N[b]|N[c])
        # Every D here is a cop triple that leaves r no safe old or new reply.
        traps = [set() for _ in N]
        for D in combinations_with_replacement(range(n),3):
            s = safe(D)
            avoid = outside(D)
            for r in range(n):
                if not (N[r]&s or F.P[r]&avoid):
                    traps[r].add(D)
        @lru_cache(None)
        def doomed(C,r):
            return not traps[r].isdisjoint(moves(C))

        if any(doomed(C,r) for C,r in W):
            stats[n,'immediate contradiction'] += 1
            return
        best = None
        for C,r in W:
            for D in moves(C):
                old = safe(D)&N[r]
                if any(not doomed(D,s) for s in bits(old)): continue
                fresh = outside(D)&F.P[r]
                key = (fresh.bit_count(),r,D,C)
                if best is None or key<best[0]: best = (key,fresh)
        if best is None:
            stats[n,'no forcing move with these rules'] += 1
            example.setdefault('stalled',(F.g,W))
            return
        (size,r,D,C),fresh = best
        if not size:
            stats[n,'two-step contradiction'] += 1
            return
        stats[n,'branch'] += 1
        for t in bits(fresh):
            visit(F.child(int(F.X[t])), W+((D,n),))

    g = seed(k)
    tests = [(s,bad5.get(sub(g,s,p5),())) for s in combinations(range(8),5)]
    X = np.array([m for m in range(256) if all(
        sum((m>>v&1)<<j for j,v in enumerate(s)) not in b for s,b in tests if b)],dtype=np.uint64)
    timed = False
    try:
        visit(Types(g,X),initial)
    except Timeout:
        timed = True
    print("mask",k,"time cutoff",timed,"seconds",round(monotonic()-begin,2),
          "max order",max(n for n,tag in stats),"totals",
          {tag:sum(v for (n,t),v in stats.items() if t==tag)
           for tag in sorted({tag for n,tag in stats})},
          "first stalled order",len(example['stalled'][0]) if example else None,flush=True)

for k in (0,1,4,3,6,2,7):
    run(k)
```
