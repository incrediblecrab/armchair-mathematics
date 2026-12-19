```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="rooted_c6_", dir="."))
source = r'''
from itertools import combinations, combinations_with_replacement, product, islice
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import random
import numpy as np
from pysat.solvers import Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def paths6(A):
    def extend(p, avail):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield tuple(p)
            return
        row = A[p[-1]]
        for w in bits(row & avail):
            yield from extend(p + [w], avail & ~row)
    full = (1 << len(A)) - 1
    for v in range(len(A)):
        yield from extend([v], full ^ (1 << v))

def local(*masks, edge=False):
    A = [0] * (6 + len(masks))
    def link(i,j):
        A[i] |= 1 << j
        A[j] |= 1 << i
    for i in range(6):
        link(i, (i+1)%6)
    for j,m in enumerate(masks,6):
        for i in bits(m):
            link(i,j)
    if edge:
        link(6,7)
    return A

@lru_cache(None)
def tables():
    M = tuple(m for m in range(64) if next(paths6(local(m)), None) is None)
    rules = []
    counts = []
    for edge in (False,True):
        groups = defaultdict(list)
        count = 0
        for a in M:
            bad = tuple(b for b in M if next(paths6(local(a,b,edge=edge)),None) is not None)
            if bad:
                groups[bad].append(a)
            count += len(M)-len(bad)
        rules.extend((edge, tuple(S), B) for B,S in groups.items())
        counts.append(count)
    H = local()
    HD = tuple(C for C in combinations(range(6),3)
               if all(any(v == h or (H[h] >> v) & 1 for h in C) for v in range(6)))
    print("compatible one-vertex masks:", M,
          "compatible ordered mask pairs (nonedge,edge):", counts,
          "of", len(M)**2, "each; hex-dominating distinct triples:", len(HD), flush=True)
    return M, rules, HD

def expansion(mask,B):
    out = 0
    for w in bits(mask):
        out |= B[w]
    return out

def traps(C,B):
    full = (1 << len(B))-1
    a,b,c = C
    left = full & ~(B[a] | B[b] | B[c])
    blocked = {}
    if left:
        for i,j,k in product(bits(B[a]),bits(B[b]),bits(B[c])):
            if (a == b and i > j) or (b == c and j > k):
                continue
            can_reply = expansion(full & ~(B[i]|B[j]|B[k]), B)
            hit = left & ~can_reply
            for r in bits(hit):
                blocked[r] = (i,j,k)
            left ^= hit
            if not left:
                break
    return left,blocked

class Game:
    def __init__(self,B):
        n = len(B)
        b = np.array(B, dtype=np.uint32)
        self.safe = ((1<<n)-1) ^ (b[:,None,None] | b[None,:,None] | b[None,None,:])
        self.moves = [list(bits(x)) for x in B]
        self.tabs = []
        for off in range(0,n,8):
            self.tabs.append(np.array([expansion(x<<off,B) for x in
                                       range(1<<min(8,n-off))],dtype=np.uint32))
    def step(self,F):
        # Before the cops move: safe now, and for EVERY move D
        # there is a pass or edge from r to some w in F[D].
        T = np.zeros_like(F)
        for t,tab in enumerate(self.tabs):
            T |= tab[(F >> (8*t)) & 255]
        for axis in range(3):
            V = T.swapaxes(0,axis)
            T = np.stack([np.bitwise_and.reduce(V[L],axis=0) for L in self.moves]).swapaxes(0,axis)
        return self.safe & T

def verify_counterexample(A,F):
    n = len(A)
    full = (1<<n)-1
    B = [x | 1<<i for i,x in enumerate(A)]
    checked = 0
    for U in combinations(range(n),6):
        S = sum(1<<i for i in U)
        degrees = sorted((A[i]&S).bit_count() for i in U)
        if degrees == [1,1,2,2,2,2]:
            reach = 1 << U[0]
            while True:
                new = expansion(reach,B) & S
                if new == reach:
                    break
                reach = new
            assert reach != S, ("induced P6",U)
        checked += 1
    triples = list(combinations_with_replacement(range(n),3))
    reply = {D:expansion(int(F[D]),B) for D in triples}
    transitions = 0
    for C in triples:
        a,b,c = C
        f = int(F[C])
        assert f and not (f & (B[a]|B[b]|B[c]))
        for D in product(*(bits(B[i]) for i in C)):
            assert not (f & ~reply[tuple(sorted(D))])
            transitions += 1
    print("COUNTEREXAMPLE n =",n,"edges =",[(i,j) for i,j in combinations(range(n),2) if A[i]>>j&1],
          "six-subsets checked =",checked,"placement/move pairs checked =",transitions,
          "fixed-point masks in lexicographic combinations_with_replacement order =",
          [int(F[C]) for C in triples],flush=True)

class Search:
    T = 1
    def var(self):
        self.top += 1
        return self.top
    def add(self,*lits):
        L = set(lits)
        if 1 in L:
            return
        L.discard(-1)
        if not any(-x in L for x in L):
            self.s.add_clause(list(L))
    def conjunction(self,L):
        K = frozenset(L) - {1}
        if -1 in K or any(-x in K for x in K):
            return -1
        if not K:
            return 1
        if len(K)==1:
            return next(iter(K))
        if K not in self.gates:
            g = self.var()
            self.gates[K] = g
            for x in K:
                self.add(-g,x)
            self.add(g,*(-x for x in K))
        return self.gates[K]
    def group(self,v,S):
        S = frozenset(S)
        if not S:
            return -1
        if S == self.alltypes:
            return 1
        if len(S)*2 > len(self.M):
            return -self.group(v,self.alltypes-S)
        if len(S)==1:
            return self.ty[v,next(iter(S))]
        key = (v,S)
        if key not in self.groups:
            g = self.var()
            self.groups[key] = g
            self.add(-g,*(self.ty[v,m] for m in S))
            self.add(g,*(self.ty[v,m] for m in self.alltypes-S))
        return self.groups[key]
    def __init__(self,n,seed,s):
        self.s = s
        self.top = 1
        s.add_clause([1])
        self.n = n
        self.V = range(n)
        self.X = range(6,n)
        self.M, rules, HD = tables()
        self.alltypes = frozenset(self.M)
        self.gates,self.ty,self.groups,self.starts = {},{},{},{}
        self.addedtraps = set()
        self.E = E = [[1]*n for _ in self.V]
        rng = random.Random(seed)
        edges = list(combinations(self.V,2))
        rng.shuffle(edges)  # Variable numbering only; no graph restriction.
        for i,j in edges:
            E[i][j] = E[j][i] = (1 if (j-i) in (1,5) else -1) if j<6 else self.var()
        for v in self.X:
            for m in self.M:
                g = self.var()
                self.ty[v,m] = g
                for h in range(6):
                    self.add(-g,E[v][h] if m>>h&1 else -E[v][h])
            self.add(*(self.ty[v,m] for m in self.M))
        for edge,S,B in rules:
            L = {x:self.group(x,S) for x in self.X}
            R = {x:self.group(x,B) for x in self.X}
            for x,y in combinations(self.X,2):
                self.add(-L[x],-R[y],-E[x][y] if edge else E[x][y])
        for C in HD:
            mask = sum(1<<h for h in C)
            S = [m for m in self.M if not m&mask]
            self.add(*(self.group(x,S) for x in self.X))
        # A connected P6-free graph has diameter <=4 (shortest paths are induced).
        # Certify distance at most 4 to the root set without ordering exterior vertices.
        prev = {v:-self.ty[v,0] for v in self.X}
        for level in (2,3,4):
            curr = {v:(self.var() if level<4 else 1) for v in self.X}
            for v in self.X:
                self.add(-curr[v],prev[v],*(self.conjunction((E[v][u],prev[u]))
                                             for u in self.X if u!=v))
            prev = curr
        self.register((0,0,1))
        phases = []
        for v in self.X:
            m = rng.choice(self.M)
            phases.extend(self.ty[v,h] if h==m else -self.ty[v,h] for h in self.M)
            phases.extend(E[v][h] if m>>h&1 else -E[v][h] for h in range(6))
        density = rng.choice((.18,.32,.5,.68,.82))
        phases.extend(E[x][y] if rng.random()<density else -E[x][y] for x,y in combinations(self.X,2))
        s.set_phases(phases)
    def outside(self,D,w):
        return self.conjunction(-self.E[d][w] for d in D)
    def register(self,C):
        if C not in self.starts:
            Q = {}
            for r in self.V:
                safe = self.outside(C,r)
                if safe != -1:
                    Q[r] = self.var()
                    self.add(-Q[r],safe)
            self.add(*Q.values())
            self.starts[C] = Q
    def cut_opening(self,C,blocked):
        self.register(C)
        for r,D in blocked.items():
            key = C,r,D
            if key in self.addedtraps:
                continue
            self.addedtraps.add(key)
            guards = [-self.E[c][d] for c,d in zip(C,D)]
            replies = [self.conjunction((self.E[r][w],self.outside(D,w))) for w in self.V]
            self.add(-self.starts[C][r],*guards,*replies)
    def graph(self):
        model = self.s.get_model()
        A = [0]*self.n
        for i,j in combinations(self.V,2):
            x = self.E[i][j]
            if x == 1 or (x>1 and model[x-1]>0):
                A[i] |= 1<<j
                A[j] |= 1<<i
        return A
    def cut_path(self,P):
        self.add(*(-self.E[u][v] if j==i+1 else self.E[u][v]
                   for i,u in enumerate(P) for j,v in enumerate(P) if i<j))
    def block_graph(self,A):
        self.add(*(-self.E[i][j] if A[i]>>j&1 else self.E[i][j]
                   for i,j in combinations(self.V,2)))

def trial(n,seed,seconds):
    start = monotonic()
    stats = Counter()
    root = (0,0,1)
    triples = list(combinations_with_replacement(range(n),3))
    status = "time budget"
    with Minisat22() as s:
        S = Search(n,seed,s)
        while monotonic()-start < seconds:
            s.conf_budget(350)
            ok = s.solve_limited()
            if ok is None:
                stats["conflict_slices"] += 1
                continue
            if not ok:
                status = "EXHAUSTED"
                break
            A = S.graph()
            B = [x | (1<<i) for i,x in enumerate(A)]
            reach = 1
            while expansion(reach,B) != reach:
                reach = expansion(reach,B)
            assert reach == (1<<n)-1
            stats["models"] += 1
            P = list(islice(paths6(A),96))
            for p in P:
                S.cut_path(p)
            stats["path_cuts"] += len(P)
            stats["with_P6" if P else "P6_free"] += 1
            left,blocked = traps(root,B)
            if not left:
                S.cut_opening(root,blocked)
                if not P:
                    stats["free_root_wins_by_2"] += 1
                continue
            if P:
                continue
            stats["free_pass_root"] += 1
            game = Game(B)
            F = game.step(game.safe)
            assert int(F[root]) == left
            winners = [C for C in triples if not F[C]]
            if winners:
                stats["free_other_wins_by_2"] += 1
                # One cheapest placement and one with the most initially safe starts.
                winners.sort(key=lambda C:int(game.safe[C]).bit_count())
                for C in dict.fromkeys((winners[0],winners[-1])):
                    remain,blocked = traps(C,B)
                    assert not remain
                    S.cut_opening(C,blocked)
                continue
            stats["full_game_solves"] += 1
            while True:
                G = game.step(F)
                if np.array_equal(F,G):
                    break
                F = G
            if all(F[C] for C in triples):
                verify_counterexample(A,F)
                status = "CERTIFIED"
                break
            stats["full_game_cops_win"] += 1
            S.block_graph(A)
        print("n",n,"seed",seed,status,"seconds",round(monotonic()-start,2),
              dict(stats),"registered openings",len(S.starts),
              "distinct conditional trap cuts",len(S.addedtraps),
              "SAT conflicts",s.accum_stats()["conflicts"],flush=True)
    return status
'''
(work / "search.py").write_text(source, encoding="ascii")
print("Reusable search module:", work / "search.py", flush=True)
import sys
sys.path.insert(0,str(work.resolve()))
from search import tables, trial
tables()
for j in range(5):
    if trial(19,19000+j,45) in ("CERTIFIED","EXHAUSTED"):
        break
```
