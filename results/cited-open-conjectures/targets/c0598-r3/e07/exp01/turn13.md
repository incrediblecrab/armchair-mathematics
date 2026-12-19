```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
X = tuple(range(13,18))
D = (12,18,19,20,21,22)
full = (1<<23)-1

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def components(A,s):
    while s:
        f = c = s & -s
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & s & ~c
            c |= f
        yield c
        s ^= c

def paths(A,first):
    count = [0]*6
    def dfs(i,d,av):
        if d==5:
            count[d] += 1
            return True
        count[d] += 1
        child = av & ~A[i]
        for j in bits(av&A[i]):
            if dfs(j,d+1,child) and first:
                return True
        return False
    for i in range(len(A)):
        if dfs(i,0,((1<<len(A))-1)^(1<<i)) and first:
            return True
    return False if first else (count[0],*(x//2 for x in count[1:]))

def twogame(A,s):
    loc = list(bits(s))
    N = {i:(A[i]|1<<i)&s for i in loc}
    pairs = list(combinations_with_replacement(loc,2))
    moves = {p:{tuple(sorted((i,j))) for i in bits(N[p[0]]) for j in bits(N[p[1]])} for p in pairs}
    T = {p:s & ~(N[p[0]]|N[p[1]]) for p in pairs}
    trace = []
    while True:
        trace.append(sum(t.bit_count() for t in T.values()))
        E = {p:sum(1<<j for j in loc if N[j]&t) for p,t in T.items()}
        new = T.copy()
        for p in pairs:
            for dest in moves[p]:
                new[p] &= E[dest]
        if new==T:
            return trace
        T = new

# Audit the order-22 degree witnesses without relying on aggregate output
# or an assumption that all vertices outside N[v] lie in the hard component.
R1 = (590,1173,2339,1137,2218,796,2441,850,1252,3233,2826,1620)
for ci,(A,ms) in enumerate(((R,(0,85,106,420,1554,2696,3329)),
                            (R1,(0,1620,2826,3233,3668,3745,3850)))):
    triples = [(a,b,c) for a in range(12) for b in bits(A[a])
               for c in bits(A[b]&~(A[a]|1<<a))]
    def witness(x,y):
        return next(((a,b,c) for a,b,c in triples
                     if (x & (1<<a|1<<b|1<<c))==1<<a
                     and not y & (1<<a|1<<b|1<<c)),None)
    witnesses = {(x,y):witness(x,y) for x,y in product(ms,repeat=2)}
    hist = Counter()
    reps = {}
    for M in combinations_with_replacement(ms,7):
        if not any(M) or any(A[j].bit_count()+sum(m>>j&1 for m in M)>7 for j in range(12)):
            continue
        required = [[] for _ in M]
        for i,j in combinations(range(7),2):
            a,b = M[i],M[j]
            if witnesses[a,b]:
                P = (13+j,12,13+i,*witnesses[a,b])
            elif witnesses[b,a]:
                P = (13+i,12,13+j,*witnesses[b,a])
            else:
                continue
            required[i].append((j,P))
            required[j].append((i,P))
        deg = [1+m.bit_count()+len(W) for m,W in zip(M,required)]
        i = max(range(7),key=deg.__getitem__)
        assert deg[i]>7
        # Independently inspect all 15 pairs of every path used to prove
        # the winning degree witness, with the tested X--X edge absent.
        H = list(A)+[0]*10
        for t,m in enumerate(M,13):
            edge(H,12,t)
            for a in bits(m):
                edge(H,t,a)
        for _,P in required[i]:
            assert len(set(P))==6
            assert all(bool(H[P[t]] & (1<<P[u]))==(u==t+1)
                       for t,u in combinations(range(6),2))
        hist[deg[i]] += 1
        reps.setdefault(deg[i],(M,13+i,required[i]))
    print("order 22, d=7, core",ci,"direct six-vertex witness histogram (labeled trace multisets)",
          sorted(hist.items()),"one rebuildable witness per degree",reps,flush=True)

# Look for a stationary strategy valid on each actual completion of the
# strict partial interval, distinguishing game-theoretic necessity from
# the power of a branch test.  Vertex 0 has its entire row fixed.
F = list(R)+[0]*11
for x in X:
    edge(F,12,x)
    for r in bits(85):
        edge(F,x,r)
for i,j in ((18,19),(20,21),(20,22),(21,22),(13,18),(14,20)):
    edge(F,i,j)
res = 4095 & ~(R[0]|1)
print("guard 0, fixed residual within R",list(bits(res)),
      "local two-cop traces",[twogame(R,c) for c in components(R,res)])
dopt = [(0,i) for i in range(1,6)]+[(i,j) for i in (1,2) for j in (3,4,5)]
xx = list(combinations(range(5),2))
degs = [tuple(sum((s>>e)&1 for e,p in enumerate(xx) if i in p) for i in range(5))
        for s in range(1024)]

@lru_cache(None)
def xoptions(slack):
    return [s for s,degrees in enumerate(degs) if all(t<=d for t,d in zip(degrees,slack))]

dtraces = Counter()
audit = Counter()
witnesses = {}
for m in range(2048):
    H = [0]*6
    for i,j in ((1,2),(3,4),(3,5),(4,5)):
        edge(H,i,j)
    for k in bits(m):
        edge(H,*dopt[k])
    cc = tuple(components(H,63))
    traces = [twogame(H,c) for c in cc]
    assert all(t[-1]==0 for t in traces)
    dtraces[max(len(t)-1 for t in traces)] += 1
    # In any P6-free completion, each x sees whole D-components:
    # mixing on one component gives z-y-x-0-1-8 across a boundary edge.
    options = []
    for i in range(5):
        forced = 1 | (2 if i==0 else 8 if i==1 else 0)
        options.append([s for s in range(64) if (s&forced)==forced
                        and all((s&c) in (0,c) for c in cc)])
    base = F.copy()
    for i in range(6):
        for j in bits(H[i]):
            edge(base,D[i],D[j])
    for rows in product(*options):
        B = base.copy()
        for i,row in enumerate(rows):
            for j in bits(row):
                edge(B,X[i],D[j])
        for s in xoptions(tuple(6-row.bit_count() for row in rows)):
            A = B.copy()
            for e in bits(s):
                i,j = xx[e]
                edge(A,X[i],X[j])
            assert max(a.bit_count() for a in A)==10
            audit["all uniform Delta=10 completions"] += 1
            # This time the P6 verdict is from the uncontracted 23-vertex
            # graph, not the cached symbolic path search in the quotient.
            if paths(A,True):
                audit["contains P6"] += 1
                continue
            audit["P6-free"] += 1
            dup = any((A[i]&~(1<<j))==(A[j]&~(1<<i)) for i,j in combinations(range(23),2))
            red = next(((u,v) for u in range(23) for v in range(23) if u!=v
                        and not (A[u]&~(A[v]|1<<v))),None)
            audit["twin-free"] += int(not dup)
            audit["passes all ordered private-neighbor tests"] += int(red is None)
            category = "irreducible" if red is None else "twin-free reducible" if not dup else "twins"
            if category not in witnesses:
                witnesses[category] = (m,rows,s,red,A,paths(A,False))
print("guard 0: all 2048 D graphs by worst local two-cop deletion rounds",dtraces)
print("independent uncontracted Delta=10 audit of the strict interval",audit)
for k,v in witnesses.items():
    print("representative",k,"D mask, X-to-D rows, X-X mask, reducible pair, adjacency, P1..P6",v)
```
