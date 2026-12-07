```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
import time

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(S):
    return sum(1 << v for v in S)

E = list(combinations(range(5), 2))
def seed(h, w):
    A = [0] * 11
    def edge(i, j):
        A[i] |= 1 << j
        A[j] |= 1 << i
    for i in range(1, 6):
        edge(0, i)
        edge(i, i + 5)
    for k, (i, j) in enumerate(E):
        if not h >> k & 1:
            edge(i + 1, j + 1)
        if w >> k & 1:
            edge(i + 6, j + 6)
    return tuple(A)

def add(A, m):
    return tuple(a | ((m >> i & 1) << len(A)) for i, a in enumerate(A)) + (m,)

def p6(A):
    def rec(v, av, k):
        q = av & A[v]
        return bool(q) if k == 1 else any(rec(j, av & ~A[v], k-1) for j in bits(q))
    return any(rec(v, ((1 << len(A))-1) ^ (1 << v), 5) for v in range(len(A)))

def cc(A, S, comp=False):
    seen = todo = S & -S
    while todo:
        b = todo & -todo
        todo ^= b
        a = A[b.bit_length()-1]
        nxt = S & ~seen & (~a if comp else a)
        seen |= nxt
        todo |= nxt
    return seen

def key(A, S):
    return sum(((A[i] >> j) & 1) << k for k, (i,j) in enumerate(combinations(S,2)))

bad5, bad4 = {}, {}
for p in permutations(range(6)):
    edges = {tuple(sorted(t)) for t in zip(p, p[1:])}
    k5 = sum((pair in edges) << k for k,pair in enumerate(E))
    b5 = sum(((i,5) in edges) << i for i in range(5))
    bad5.setdefault(k5,set()).add(b5)
    k4 = sum((pair in edges) << k for k,pair in enumerate(combinations(range(4),2)))
    b4 = sum(((i,4) in edges) << i for i in range(4))
    bad4.setdefault(k4,{}).setdefault(b4,set()).add((b5&15,b5>>4))

def classes(cols, full, S):
    a = [full]
    for v in S:
        col = cols[v]
        a = [b & ~col for b in a] + [b & col for b in a]
    return a

class Node:
    def __init__(self,A,X):
        self.A, self.X, self.n = A, X, len(A)
        self.full = (1 << len(X))-1
        self.yes = [sum(1<<k for k,m in enumerate(X) if m>>v&1) for v in range(self.n)]
        self.rel = None

    def relations(self):
        if self.rel is not None:
            return self.rel
        # rel[e][u] = allowable types v for a second fresh vertex
        # with edge indicator e to a fresh vertex of type u.
        R = [[self.full]*len(self.X) for _ in (0,1)]
        for S in combinations(range(self.n),4):
            rules = bad4.get(key(self.A,S))
            if not rules:
                continue
            cols = classes(self.yes,self.full,S)
            for u, pairs in rules.items():
                if not cols[u]:
                    continue
                no = [0,0]
                for v,e in pairs:
                    no[e] |= cols[v]
                if no[0] or no[1]:
                    a,b = ~no[0],~no[1]
                    for k in bits(cols[u]):
                        R[0][k] &= a
                        R[1][k] &= b
        self.rel = R
        return R

    def child(self,k):
        R = self.relations()
        X = [self.X[v] for v in bits(R[0][k])]
        X.extend(self.X[v] | (1<<self.n) for v in bits(R[1][k]))
        return Node(add(self.A,self.X[k]),X)

def base(A):
    X = [m for m in range(2048) if m&63]
    N = Node(A,X)
    keep = N.full
    for S in combinations(range(11),5):
        rules = bad5.get(key(A,S))
        if rules:
            cols = classes(N.yes,N.full,S)
            for m in rules:
                keep &= ~cols[m]
    return Node(A,[X[i] for i in bits(keep)])

def smaller(N):
    A,n = N.A,N.n
    for k in range(2,6):
        for vs in combinations(range(n),k):
            s = covered = mask(vs)
            seen = 0
            for v in vs:
                covered |= A[v]
                seen |= N.yes[v]
            if covered == (1<<n)-1 and seen == N.full and cc(A,s,True) != s:
                return vs

def game(N, target=None):
    # Cops move on the named graph. Robbers use all compatible types.
    # For a robber on a named vertex, its open-neighborhood type is a
    # valid false twin. Equality/passing is also admitted explicitly.
    A, n = N.A, N.n
    R = [row | (1<<j) for j,row in enumerate(N.relations()[1])]
    Cs = list(combinations_with_replacement(range(n),3))
    ids = {c:i for i,c in enumerate(Cs)}
    T = [N.full & ~(N.yes[i]|N.yes[j]|N.yes[k]) for i,j,k in Cs]
    if target:
        C,r = target
        ci,ri = ids[C], N.X.index(A[r])
    def lost():
        return (0 in T) or (target is not None and not (T[ci]>>ri&1))
    if lost():
        return None
    nb = [list(bits(a|1<<v)) for v,a in enumerate(A)]
    D = [set(ids[tuple(sorted(t))] for t in product(nb[i],nb[j],nb[k])) for i,j,k in Cs]
    @lru_cache(None)
    def reach(m):
        x = 0
        for j in bits(m):
            x |= R[j]
            if x == N.full:
                break
        return x
    while True:
        reachT = [reach(m) for m in T]
        U = []
        for j,m in enumerate(T):
            for d in D[j]:
                m &= reachT[d]
                if not m:
                    return None
            U.append(m)
        if U == T:
            return dict(zip(Cs,T))
        T = U
        if lost():
            return None

maps = []
for p in permutations(range(5)):
    im = [1<<E.index(tuple(sorted((p[i],p[j])))) for i,j in E]
    row = [0]*1024
    for m in range(1,1024):
        b = m&-m
        row[m] = row[m^b] | im[b.bit_length()-1]
    maps.append(row)

tot = Counter()
survivors = []
for h in range(1024):
    if any(f[h]<h for f in maps):
        continue
    H = [0]*5
    for k,(i,j) in enumerate(E):
        if h>>k&1:
            H[i] |= 1<<j
            H[j] |= 1<<i
    if cc(H,31)!=31:
        continue
    tot["shapes"] += 1
    aut = [f for f in maps if f[h]==h]
    pairs = [(0,i+1,j+1) for i,j in E if H[i]|H[j]|(1<<i)|(1<<j)==31]
    for w in range(1024):
        orb = {f[w] for f in aut}
        if min(orb)!=w:
            continue
        tot["patterns"] += len(orb)
        A = seed(h,w)
        if p6(A):
            continue
        tot["free_patterns"] += len(orb)
        tot["free_orbits"] += 1
        N = base(A)
        S = smaller(N)
        if S:
            tot["seed_smaller"] += 1
            print(h,w,"smaller",S,flush=True)
            continue
        T = game(N)
        if T is None:
            tot["seed_game_closed"] += 1
            print(h,w,"empty type-game opening",flush=True)
            continue
        C = min(pairs,key=lambda c:(T[c].bit_count(),c))
        local = Counter()
        for k in bits(T[C]):
            m = N.X[k]
            B = N.child(k)
            assert not p6(B.A) and B.A[-1] in B.X
            # A named robber can also be given a fresh false twin, so
            # this includes root masks of already named private vertices.
            if smaller(B):
                local["root_smaller"] += 1
            elif game(B,(C,11)) is None:
                local["root_game_closed"] += 1
            else:
                local["root_unresolved"] += 1
                survivors.append((h,w,C,m))
        tot.update(local)
        print(h,w,C,dict(local),flush=True)
print("TOTAL",dict(tot))
print("ROOTS",survivors)
```
