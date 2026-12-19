```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from math import comb
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import ITotalizer

s, m = 4, 7
n = s+m
B = comb(s,2)+s*m+(m+3)//2
start = monotonic()

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def profiles(F):
    # Minimum exceptional count for a join of two nonempty cluster graphs,
    # first with blocks of order <=2, then with blocks of unrestricted order.
    N = [(sum(1 << v for v in F[u])) for u in range(m)]
    full = (1 << m)-1
    cluster, match = set(), set()
    for Z in range(1,full+1):
        left = Z
        mx = 0
        while left:
            u = (left & -left).bit_length()-1
            block = (N[u] | (1 << u)) & Z
            if any(((N[b.bit_length()-1] | b) & Z) != block for b in bits(block)):
                break
            mx = max(mx,block.bit_count())
            left &= ~block
        else:
            cluster.add(Z)
            if mx <= 2:
                match.add(Z)
    ds = [m,m]
    for X in cluster:
        Y0 = full ^ X
        for b in bits(X):
            Y0 &= N[b.bit_length()-1]
        Y = Y0
        while Y:
            if Y in cluster:
                d = m-X.bit_count()-Y.bit_count()
                ds[1] = min(ds[1],d)
                if X in match and Y in match:
                    ds[0] = min(ds[0],d)
            Y = (Y-1) & Y0
    return tuple(ds)

ext = list(combinations(range(m),2))
w = s*m
full = (1 << w)-1
pairs = {(i,s+j):1 << (i*m+j) for i in range(s) for j in range(m)}
pairs.update({(s+i,s+j):1 << (w+h) for h,(i,j) in enumerate(ext)})
pairs.update({ij:0 for ij in combinations(range(s),2)})
def edge(u,v):
    return pairs[min(u,v),max(u,v)]

groups = defaultdict(set)
for U in combinations(range(n),s+4):
    Z = sum(pairs[ij] for ij in combinations(U,2))
    for P in combinations(U,4):
        for a,b,c,d in permutations(P):
            if a < d:
                T = Z & ~(edge(a,b) | edge(b,c) | edge(c,d))
                groups[T >> w].add(T & full)

def minimal(A):
    cols = [0]*w
    indexed = 0
    keep = []
    for z in sorted(A,key=int.bit_count):
        possible = indexed
        for b in bits(full ^ z):
            possible &= ~cols[b.bit_length()-1]
            if not possible:
                break
        if possible:
            continue
        tag = 1 << len(keep)
        indexed |= tag
        keep.append(z)
        for b in bits(z):
            cols[b.bit_length()-1] |= tag
    return keep

def direct(F,M):
    G = nx.complete_graph(s)
    G.add_nodes_from(range(s,n))
    G.add_edges_from((s+i,s+j) for i,j in F.edges)
    G.add_edges_from((i,s+j) for i in range(s) for j in range(m) if M >> (i*m+j) & 1)
    def witness():
        for C in combinations(range(n),s):
            if not all(G.has_edge(*e) for e in combinations(C,2)):
                continue
            V = set.intersection(*(set(G[u]) for u in C))
            for P in permutations(sorted(V),4):
                if all(G.has_edge(*e) for e in zip(P,P[1:])):
                    return C,P
    assert G.number_of_edges() < B and witness() is None
    cert = {}
    for u,v in list(nx.non_edges(G)):
        G.add_edge(u,v)
        cert[u,v] = witness()
        assert cert[u,v] is not None
        G.remove_edge(u,v)
    print("STRICT",s,m,B,sorted(G.edges()),cert,flush=True)

def test(F):
    holes = sum(1 << h for h,ij in enumerate(ext) if not F.has_edge(*ij))
    cap = B-1-comb(s,2)-F.number_of_edges()
    fam = {b:set() for b in (0,*bits(holes))}
    for outside,L in groups.items():
        bad = outside & holes
        if bad in fam:
            fam[bad].update(L)
    if 0 in fam[0] or any(not L for b,L in fam.items() if b):
        return "fixed-exterior obstruction"
    with Solver(name='g4') as S:
        top = w
        def new():
            nonlocal top
            top += 1
            return top
        # A universal vertex would reduce s=4 to the proved s=3 case
        # at the same m, so a strict witness cannot have one.
        for i in range(s):
            S.add_clause([-(1+i*m+j) for j in range(m)])
        for j in range(m):
            if F.degree(j) == m-1:
                S.add_clause([-(1+i*m+j) for i in range(s)])
        for i in range(s-1):
            p = []
            for j in range(m):
                a, b = 1+i*m+j, 1+(i+1)*m+j
                S.add_clause(p+[-a,b])
                nxt = new()
                S.add_clause(p+[a,b,nxt])
                S.add_clause(p+[-a,-b,nxt])
                p = [-nxt]
        with ITotalizer(lits=list(range(1,w+1)),ubound=min(cap,w),top_id=top) as T:
            S.append_formula(T.cnf.clauses)
            top = T.top_id
            if cap < w:
                S.add_clause([-T.rhs[cap]])
        base = minimal(fam[0])
        for z in base:
            S.add_clause([-b.bit_length() for b in bits(z)])
        aux = {}
        def term(z):
            if z not in aux:
                a = aux[z] = new()
                for b in bits(z):
                    S.add_clause([-a,b.bit_length()])
            return aux[z]
        # Add repairs starting with the most constrained exterior nonedges.
        for b in sorted(bits(holes), key=lambda h:len(fam[h])):
            S.add_clause([term(z) for z in minimal(fam[b])])
            if not S.solve():
                return "exterior repairs impossible"
        L = [[] for _ in range(w)]
        for z in base:
            for b in bits(z):
                L[b.bit_length()-1].append(term(z ^ b))
        for j,lst in enumerate(L):
            S.add_clause([j+1]+lst)
        if not S.solve():
            return "spoke repairs impossible"
        model = set(S.get_model())
        direct(F,sum(1 << j for j in range(w) if j+1 in model))
        return "STRICT"

pool = []
for i,F in enumerate(nx.graph_atlas_g()):
    if len(F) == m:
        dm, dc = profiles(F)
        if dc <= 4:
            pool.append((dc,dm,i,F))
pool.sort(key=lambda t:t[:3])
print("scope by (minimum cluster exceptions,minimum matching exceptions)",
      sorted(Counter((a,b) for a,b,_,_ in pool).items()),flush=True)
stats = defaultdict(Counter)
for j,(dc,dm,i,F) in enumerate(pool):
    if monotonic()-start > 260:
        break
    ans = test(F)
    stats[dc][ans] += 1
    if ans == "STRICT":
        break
    if (j+1) % 150 == 0:
        print("completed",j+1,"seconds",round(monotonic()-start,1),flush=True)
print("completed",sum(map(lambda c:sum(c.values()),stats.values())),
      "of",len(pool),"RHS",B,"by minimum cluster exceptions",
      {d:dict(c) for d,c in stats.items()},"seconds",round(monotonic()-start,1))
```
