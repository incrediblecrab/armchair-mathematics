```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import defaultdict, Counter
from pysat.solvers import Solver
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def U(xs):
    a = 0
    for x in xs:
        a |= x
    return a

def add(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

def key(g,s):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(comb(s,2)))

def lift(a,s):
    return sum(1<<s[i] for i in bits(a))

bad1 = defaultdict(set)
bad2 = [defaultdict(lambda: defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    g = [0]*6
    for v,w in zip(p,p[1:]):
        g[v] |= 1<<w
        g[w] |= 1<<v
    bad1[key(g,range(5))].add(g[5]&31)
    bad2[g[5]>>4&1][key(g,range(4))][g[4]&15].add(g[5]&15)

def types(g):
    n = len(g)
    full = (1<<n)-1
    ok = bytearray([1])*(full+1)
    for s in comb(range(n),5):
        e = [lift(a,s) for a in bad1.get(key(g,s),())]
        if not e:
            continue
        out = full ^ lift(31,s)
        z = out
        while True:
            for a in e:
                ok[z|a] = 0
            if not z:
                break
            z = (z-1)&out
    return [m for m in range(1,full+1) if m&63 and ok[m]]

def rel(g,M,edge):
    L = len(M)
    rows = [(1<<L)-1]*L
    for s in comb(range(len(g)),4):
        P = bad2[edge].get(key(g,s))
        if not P:
            continue
        mask = lift(15,s)
        groups = defaultdict(int)
        for i,m in enumerate(M):
            groups[m&mask] |= 1<<i
        for a,B in P.items():
            f = U(groups.get(lift(b,s),0) for b in B)
            if f:
                for i in bits(groups.get(lift(a,s),0)):
                    rows[i] &= ~f
    return rows

class Game:
    def __init__(self,g):
        self.n = n = len(g)
        self.M = M = types(g)
        self.e = e = rel(g,M,1)
        cl = [m | (1<<v) for v,m in enumerate(g)]
        self.adj = adj = cl.copy()
        for i,m in enumerate(M):
            j = n+i
            adj.append(m | (e[i]<<n) | (1<<j))
            for v in bits(m):
                adj[v] |= 1<<j
        self.C = C = list(cwr(range(n),3))
        self.ix = ix = {c:i for i,c in enumerate(C)}
        self.moves = [sorted({ix[tuple(sorted(d))] for d in product(*(bits(cl[v]) for v in c))}) for c in C]
        T = []
        for c in C:
            h = U(1<<v for v in c)
            T.append(sum(1<<j for j,m in enumerate(cl+M) if not m&h))
        self.hist = []
        while True:
            self.hist.append(sum(t.bit_count() for t in T))
            pred = [U(adj[j] for j in bits(t)) for t in T]
            S = T.copy()
            for i,ds in enumerate(self.moves):
                for d in ds:
                    S[i] &= pred[d]
                    if not S[i]:
                        break
            if S == T:
                break
            T = S
        self.T = T
    def challenge(self,c,r):
        out = []
        for d in self.moves[self.ix[c]]:
            t = self.T[d]&self.adj[r]
            if t&((1<<self.n)-1):
                continue
            opts = tuple(self.M[i] for i in bits(t>>self.n))
            out.append((len(opts),self.C[d],opts))
        return min(out,default=None)

def selection(g,G,c,r):
    n,M,T = G.n,G.M,G.T
    i0 = G.ix[c]
    if not T[i0]>>r&1:
        return "target removed"
    non = rel(g,M,0)
    L = len(M)
    with Solver(name='g4') as S:
        bad = 0
        for i,row in enumerate(non):
            for j in bits(((1<<i)-1)&~(row|G.e[i])):
                S.add_clause([-1-i,-1-j])
                bad += 1
        top = L
        V = []
        for t in T:
            row = {}
            for j in bits(t):
                top += 1
                row[j] = top
                if j>=n:
                    S.add_clause([-top,1+j-n])
            V.append(row)
        S.add_clause([V[i0][r]])
        incoming = [[] for _ in T]
        for i,ds in enumerate(G.moves):
            for d in ds:
                incoming[d].append(i)
        for d,cs in enumerate(incoming):
            cache = {}
            for i in cs:
                for j,s in V[i].items():
                    q = G.adj[j]&T[d]
                    if q not in cache:
                        top += 1
                        cache[q] = top
                        S.add_clause([-top]+[V[d][k] for k in bits(q)])
                    S.add_clause([-s,cache[q]])
        S.set_phases([-i for i in range(1,L+1)])
        if not S.solve():
            return ("UNSAT",bad)
        model = set(S.get_model())
        chosen = [m for i,m in enumerate(M,1) if i in model]
        return ("SAT",bad,len(chosen),chosen)

cycle = tuple(1<<((v+1)%6) | 1<<((v-1)%6) for v in range(6))
base = add(add(cycle,42),149)
B,D = (1,3,5),(0,1,3)
start = monotonic()
children = []
for m in (None,164,212,228,244):
    g = base if m is None else add(base,m)
    c,r = (B,7) if m is None else (D,8)
    G = Game(g)
    if m is None:
        assert len(G.M)==168 and G.hist==[2728]
    ch = G.challenge(c,r)
    print("added",m,"T",G.hist,"challenge",ch,"type coexistence",
          selection(g,G,c,r),"elapsed",round(monotonic()-start,1),flush=True)
    if m is not None and G.T[G.ix[c]]>>r&1 and ch:
        children.extend((m,z,ch[1]) for z in ch[2])

for m,z,c in children:
    g = add(add(base,m),z)
    G = Game(g)
    print("branch",(m,z),"destination",c,"types",len(G.M),"T",G.hist,
          "target survives",bool(G.T[G.ix[c]]&(1<<9)),
          "next challenge",G.challenge(c,9),"elapsed",round(monotonic()-start,1),flush=True)
```
