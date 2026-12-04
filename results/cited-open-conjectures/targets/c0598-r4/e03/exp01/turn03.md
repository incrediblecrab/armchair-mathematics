```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Glucose4

# Freeze u. Give the other two cops the induced board consisting of v,
# the C5, and the v-only satellites. Even if uv is an edge, allowing the
# robber to use v only strengthens the robber. Search for a board on
# which two cops lose, rather than searching for full graphs blindly.

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def p6s(a):
    def grow(p, avail):
        x = p[-1]
        if len(p) == 6:
            if p[0] < x:
                yield p
            return
        rest = avail & ~a[x] & ~(1 << x)
        for y in bits(avail & a[x]):
            yield from grow(p + (y,), rest)
    for x in range(len(a)):
        yield from grow((x,), (1 << len(a)) - 1)

G = [tuple(sum(1 << ((r+d*j) % 5) for j in bits(m))
           for m in range(32)) for r in range(5) for d in (-1, 1)]
def orbmax(m):
    return max(g[m] for g in G)

@lru_cache(None)
def pairkey(i,j,z):
    return min((min(g[i],g[j]),max(g[i],g[j]),z) for g in G)

# Remaining pair orbits from the independently computed one-side core cuts.
pairs_ok = set()
for i,j,zs in [
    (0,0,"01"),(0,5,"1"),(0,7,"1"),(0,11,"01"),
    (5,5,"01"),(5,7,"01"),(5,9,"01"),(5,10,"01"),
    (5,11,"01"),(5,13,"01"),(5,14,"01"),(5,25,"1"),(5,26,"01"),
    (7,7,"01"),(7,11,"01"),(7,14,"01"),(7,26,"01"),
    (11,11,"01"),(11,13,"01"),(11,21,"01")]:
    pairs_ok.update((i,j,int(z)) for z in zs)
assert len(pairs_ok) == 37

P = list(combinations(range(6), 2))
patterns = set()
for p in permutations(range(6)):
    es = {tuple(sorted(e)) for e in zip(p,p[1:])}
    patterns.add(sum(1 << j for j,e in enumerate(P) if e in es))
assert len(patterns) == 360

@lru_cache(None)
def compatible(on,off):
    return tuple(m for m in patterns if m & on == on and not m & off)

class Formula:
    def __init__(self, sat):
        self.s = sat
        self.top = 1
        sat.add_clause([1])
    def var(self):
        self.top += 1
        return self.top
    def add(self,*ls):
        if 1 not in ls:
            self.s.add_clause([v for v in ls if v != -1])

def game_formula(f,A):
    n = len(A)
    cs = list(combinations_with_replacement(range(n),2))
    W,E = {},{}
    for x,y in cs:
        for r in range(n):
            ax,ay = A[x][r],A[y][r]
            w = -1 if 1 in (ax,ay) else f.var()
            W[x,y,r] = W[y,x,r] = w
            f.add(-w,-ax)
            f.add(-w,-ay)
            E[x,y,r] = E[y,x,r] = -1 if r in (x,y) else f.var()
        f.add(*(W[x,y,r] for r in range(n)))
    for x,y in cs:
        for r in range(n):
            q = E[x,y,r]
            if q == -1:
                continue
            terms = []
            for s in range(n):
                e,w = A[r][s], W[x,y,s]
                if -1 in (e,w):
                    continue
                if e == 1:
                    terms.append(w)
                else:
                    b = f.var()
                    f.add(-b,e)
                    f.add(-b,w)
                    terms.append(b)
            f.add(-q,*terms)
    # Factor the universal simultaneous move into two coordinate moves.
    # No intervening robber reply is allowed.
    for z in range(n):
        for y in range(n):
            for r in range(n):
                if z == r or A[y][r] == 1:
                    continue
                b = f.var()
                f.add(-b,-A[y][r])
                for x in range(n):
                    f.add(-W[x,y,r],-A[x][z],b)
                for w in range(n):
                    f.add(-b,-A[y][w],E[z,w,r])
    return W

def build(f,k,M):
    n = k+6
    sats = range(6,n)
    A = [[1]*n for _ in range(n)]
    for x,y in combinations(range(n),2):
        if y < 6:
            e = 1 if x and y-x in (1,4) else -1
        elif x == 0:
            e = 1
        else:
            e = f.var()
        A[x][y] = A[y][x] = e
    masks = [m for m in range(32)
             if min(g[m] for g in G) in (0,5,7,11) and orbmax(m) <= M]
    T = {}
    for y in sats:
        for m in masks:
            b = T[y,m] = f.var()
            for h in range(5):
                e = A[h+1][y]
                f.add(-b,e if m >> h & 1 else -e)
        f.add(*(T[y,m] for m in masks))
    # Order satellites by decreasing hole mask, and break ties by the
    # other satellite incidences. This is obtained at a lex-max labeling.
    # Rotate/reflect the hole to maximize the largest mask as well.
    f.add(T[6,M])
    for y,z in combinations(sats,2):
        for a,b in [(a,b) for a in masks for b in masks]:
            if a < b:
                f.add(-T[y,a],-T[z,b])
                continue
            for e in (0,1):
                if pairkey(a,b,e) not in pairs_ok:
                    f.add(-T[y,a],-T[z,b],-A[y][z] if e else A[y][z])
        pref = 1
        for c in list(range(5,0,-1))+[w for w in sats if w not in (y,z)]:
            a,b = A[y][c],A[z][c]
            f.add(-pref,a,-b)
            new = f.var()
            f.add(-pref,a,b,new)
            f.add(-pref,-a,-b,new)
            pref = new
    # If N[h] covers every hole endpoint of a satellite edge, start at
    # v,h. The robber starts in the remaining edge of the C5. Keep h
    # stationary while the other cop approaches that edge.
    for h in range(5):
        f.add(*(A[1+j][y] for j in ((h+2)%5,(h+3)%5) for y in sats))
    # Preload path cuts with at most three satellites. Others are lazy.
    for q in combinations(range(n),6):
        if q[2] >= 6:
            continue
        es = [A[q[i]][q[j]] for i,j in P]
        on = sum(1 << j for j,e in enumerate(es) if e==1)
        off = sum(1 << j for j,e in enumerate(es) if e==-1)
        for m in compatible(on,off):
            f.add(*(-e if m>>j & 1 else e for j,e in enumerate(es)
                    if abs(e)!=1))
    return A,game_formula(f,A)

def trial(k,M,seconds):
    start = monotonic()
    with Glucose4() as sat:
        f = Formula(sat)
        A,W = build(f,k,M)
        n = len(A)
        cuts = models = 0
        while monotonic()-start < seconds:
            sat.conf_budget(350)
            ok = sat.solve_limited()
            if ok is None:
                continue
            if not ok:
                print("UNSAT",k,M,"models",models,"additional path cuts",cuts,
                      "conflicts",sat.accum_stats()["conflicts"],flush=True)
                return "UNSAT"
            models += 1
            pos = {e for e in sat.get_model() if e>0}
            a = [sum(1<<j for j,e in enumerate(row) if i!=j and e in pos)
                 for i,row in enumerate(A)]
            count = 0
            for p in p6s(a):
                f.add(*(-A[x][y] if A[x][y] in pos else A[x][y]
                        for x,y in combinations(p,2)))
                count += 1
            cuts += count
            if count:
                continue
            N = [v|(1<<i) for i,v in enumerate(a)]
            C = list(combinations_with_replacement(range(n),2))
            cert = {(x,y):sum(1<<r for r in range(n) if W[x,y,r] in pos)
                    for x,y in C}
            for (x,y),s in cert.items():
                assert s and not s & (N[x]|N[y])
                for z in bits(N[x]):
                    for w in bits(N[y]):
                        d = cert[min(z,w),max(z,w)]
                        assert all(N[r] & d for r in bits(s))
            print("TWO-COP-LOSING SIDE BOARD",k,M,"adjacency rows",a,
                  "certificate",list(cert.values()),flush=True)
            return "SIDE"
        print("LIMIT",k,M,"models",models,"additional path cuts",cuts,
              "conflicts",sat.accum_stats()["conflicts"],flush=True)
        return "LIMIT"

# A smaller hard board can be padded using adjacent true twins of a
# satellite, preserving P6-freeness and its retraction onto the old board.
print("largest-mask branches",sorted({orbmax(m) for m in (5,7,11)}),flush=True)
pending = sorted({orbmax(m) for m in (5,7,11)})
for k,budget in [(8,53),(6,20),(4,9)]:
    next_pending = []
    for M in pending:
        res = trial(k,M,budget)
        if res == "LIMIT":
            next_pending.append(M)
    pending = next_pending
```
