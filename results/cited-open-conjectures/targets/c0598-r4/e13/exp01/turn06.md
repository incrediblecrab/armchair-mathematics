```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from functools import lru_cache
from collections import Counter
from time import monotonic
from threading import Timer
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def bm(indices):
    return sum(1 << i for i in set(indices))

def named(F):
    Z = [(1<<i)|a for i,a in enumerate(F)]
    for i,a in enumerate(F):
        for j in bits(a):
            Z[j] |= 1<<i
    return Z

bad = {}
for P in permutations(range(6)):
    if P[0] > P[-1]:
        continue
    E = {tuple(sorted(ab)) for ab in zip(P,P[1:])}
    h = sum(1 << (j*(j-1)//2+i) for i,j in E if j<4)
    a,b = (bm(i for i in range(4) if (i,j) in E) for j in (4,5))
    bad.setdefault((h,int((4,5) in E),a),set()).add(b)

@lru_cache(None)
def quads(n):
    ans = []
    for f in combinations(range(n),4):
        cells = [0]*16
        for m in range(1<<n):
            cells[sum(((m>>v)&1)<<i for i,v in enumerate(f))] |= 1<<m
        ans.append((f,cells))
    return ans

@lru_cache(maxsize=256)
def bans(F,e):
    n = len(F)
    B = [0]*(1<<n)
    for f,cells in quads(n):
        h = sum(((F[b]>>a)&1)<<(j*(j-1)//2+i)
                for j,b in enumerate(f) for i,a in enumerate(f[:j]))
        for a in range(16):
            if (bs:=bad.get((h,e,a))):
                cut = sum(cells[b] for b in bs)
                for m in bits(cells[a]):
                    B[m] |= cut
    return B

@lru_cache(None)
def good(F):
    if not F:
        return 1
    H,m = F[:-1],F[-1]
    g = good(H)
    return (g & ~bans(H,0)[m]) | ((g & ~bans(H,1)[m])<<(1<<len(H)))

def paths(Z):
    def dfs(P,available):
        if len(P)==6:
            if P[0]<P[-1]:
                yield P
            return
        u = P[-1]
        for v in bits(Z[u] & available):
            yield from dfs(P+(v,), available & ~Z[u] & ~(1<<v))
    for u in range(len(Z)):
        yield from dfs((u,),((1<<len(Z))-1)^(1<<u))

# All three surviving first-rotation cases in turn 5 contain this same
# induced theta, with t=6 winning after (1,2,3)->(0,1,3).
F = (0,1,2,4,8,17,36)
n = len(F)
targets = [((1,2,3),5),((0,1,3),6)]
U = good(F)
types = list(bits(U))
assert len(types)==88

# S is the set of ALL exterior masks realized in a hypothetical graph.
# Name one actual representative of each selected mask in the SAT master.
# These representatives induce ONE P6-free graph; their edges do not
# constrain other copies of their masks in the game. A probe permits
# every lift of every type in S, including further copies of itself.
class Probe:
    def __init__(self,m):
        H = F if m is None else F+(m,)
        k = len(H)
        self.k = k
        self.ism = m is not None
        Z = named(H)
        g = good(H)
        self.A = A = Z.copy()+[0]*(1<<k)
        B = bans(H,1)
        for a in bits(g):
            for j in bits(a):
                A[j] |= 1<<(k+a)
            A[k+a] = a | ((g & ~B[a])<<k) | (1<<(k+a))
        rows = list(combinations_with_replacement(range(k),3))
        idx = {C:i for i,C in enumerate(rows)}
        self.targets = [(idx[C],1<<r) for C,r in targets]
        live = ((1<<k)-1) | (g<<k)
        self.safe = [live & ~(A[a]|A[b]|A[c]) for a,b,c in rows]
        self.moves = [tuple({idx[tuple(sorted(d))] for d in product(*(bits(Z[c]) for c in C))})
                      for C in rows]
        self.memo = {}

    def wins(self,S):
        if S in self.memo:
            return self.memo[S]
        k = self.k
        allow = S | (S<<(1<<n)) if self.ism else S
        allow = ((1<<k)-1) | (allow<<k)
        W = [w & allow for w in self.safe]
        while all(W[i] & b for i,b in self.targets):
            reach = {}
            for w in set(W):
                z = 0
                for j in bits(w):
                    z |= self.A[j]
                reach[w] = z
            RR = [reach[w] for w in W]
            new = W.copy()
            for i,ds in enumerate(self.moves):
                w = W[i]
                for d in ds:
                    w &= RR[d]
                    if not w:
                        break
                new[i] = w
            if new==W:
                self.memo[S] = True
                return True
            W = new
        self.memo[S] = False
        return False

@lru_cache(None)
def probe(m):
    return Probe(m)

sel = {a:i+1 for i,a in enumerate(types)}
edges = list(combinations(types,2))
edge = {ij:len(types)+i+1 for i,ij in enumerate(edges)}
S = Solver(name="g4")
for (a,b),e in edge.items():
    for value in (0,1):
        if (bans(F,value)[a]>>b)&1:
            S.add_clause([-sel[a],-sel[b],-e if value else e])

# Seed with safe reply obligations at the demanded named positions.
Z0 = named(F)
for C,r in targets:
    for D in {tuple(sorted(d)) for d in product(*(bits(Z0[c]) for c in C))}:
        if not (Z0[r] & ~(Z0[D[0]]|Z0[D[1]]|Z0[D[2]])):
            S.add_clause([sel[a] for a in types if (a>>r)&1 and not (a & bm(D))])

start = monotonic()
end = start+230
stats = Counter()
seenpath = set()
sizes = Counter()
def solve():
    timer = Timer(max(.01,end-monotonic()),S.interrupt)
    timer.start()
    try:
        return S.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        S.clear_interrupt()

while monotonic()<end:
    ok = solve()
    if not ok:
        print("MASTER", "UNSAT" if ok is False else "timeout",flush=True)
        break
    pos = set(S.get_model())
    chosen = [a for a in types if sel[a] in pos]
    supp = bm(chosen)
    stats["supports tested"] += 1
    sizes[len(chosen)] += 1

    # Monotonicity: a failure for support S persists for all its subsets.
    # Enlarge a failed support before cutting, to obtain a short clause.
    failed = False
    for m in [None]+sorted(chosen,key=lambda a:(a.bit_count(),a)):
        P = probe(m)
        if P.wins(supp):
            continue
        enlarged = supp
        missing = list(bits(U & ~supp))
        def grow(group):
            global enlarged
            if not group or monotonic()>end:
                return
            z = enlarged | bm(group)
            if not P.wins(z):
                enlarged = z
            elif len(group)>1:
                h = len(group)//2
                grow(group[:h])
                grow(group[h:])
        grow(missing)
        clause = ([] if m is None else [-sel[m]])+[sel[a] for a in bits(U & ~enlarged)]
        S.add_clause(clause)
        stats["base cuts" if m is None else "conditional probe cuts"] += 1
        failed = True
        break
    if failed:
        if stats["supports tested"]%50==0:
            print("progress",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
        continue

    H = list(F)
    for j,b in enumerate(chosen):
        H.append(b | bm(n+i for i,a in enumerate(chosen[:j]) if edge[a,b] in pos))
    badpaths = list(islice(paths(named(H)),180))
    if not badpaths:
        print("SAT: jointly realizable support and all single-probe kernels",
              "support",chosen,"representative earlier-neighbor masks",H[6:],flush=True)
        break
    for Pth in badpaths:
        vs = sorted(chosen[j-n] for j in Pth if j>=n)
        c = [-sel[a] for a in vs]
        for ij in combinations(vs,2):
            e = edge[ij]
            c.append(-e if e in pos else e)
        z = tuple(c)
        if z not in seenpath:
            seenpath.add(z)
            S.add_clause(c)
    stats["path cuts"] = len(seenpath)
else:
    print("time limit: neither a joint support nor an exclusion certified",flush=True)
print("totals",dict(stats),"support-size histogram",dict(sorted(sizes.items())),
      "distinct probes",probe.cache_info().currsize,"seconds",round(monotonic()-start,1))
S.delete()
```
