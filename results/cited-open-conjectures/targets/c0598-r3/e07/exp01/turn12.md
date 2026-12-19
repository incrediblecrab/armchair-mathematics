```python
from itertools import combinations, product, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
import random

R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
X, Y = range(13,18), range(18,23)
D = (12,18,19,20,21,22)
B = 85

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
        c = t = s & -s
        while t:
            u = 0
            for i in bits(t):
                u |= A[i]
            t = u & s & ~c
            c |= t
        yield c
        s ^= c

def has6(A):
    def dfs(i,d,av):
        nxt = A[i]&av
        if d==5:
            return bool(nxt)
        av &= ~A[i]
        return any(dfs(j,d+1,av) for j in bits(nxt))
    return any(dfs(i,1,((1<<len(A))-1)^(1<<i)) for i in range(len(A)))

F = list(R)+[0]*11
for x in X:
    edge(F,12,x)
    for i in bits(B):
        edge(F,x,i)
for p,q in ((18,19),(20,21),(20,22),(21,22),(13,18),(14,20)):
    edge(F,p,q)
U = F.copy()
for i,j in combinations(range(12,23),2):
    edge(U,i,j)
free = sum((a^b).bit_count() for a,b in zip(F,U))//2
assert len(list(components(F,(1<<23)-1)))==1
assert F[0]==U[0] and F[0].bit_count()==10
print("strict interval: independent edge decisions",free,"connected completions",1<<free)

# A single induced x-a-b-c forces each x in X to be complete or
# anticomplete to each component on D: otherwise z-y-x-a-b-c is P6.
witness = next((a,b,c) for a in bits(B) for b in bits(R[a]&~B)
               for c in bits(R[b]&~B&~R[a]))
print("uniformity witness (a,b,c) for every x",witness)

# Count all P6-free completions of the whole interval. When the X-D
# incidences are uniform, each D component is a module. An induced P6
# meeting a module twice lies wholly in it (P6 has no proper nonsingleton
# module). D always contains a forced triangle and has just six vertices.
def modules_of_path(n):
    A = [0]*n
    for i in range(n-1):
        edge(A,i,i+1)
    return [s for s in range(1,(1<<n)-1) if s.bit_count()>1
            and all((A[i]&s) in (0,s) for i in bits(((1<<n)-1)^s))]
assert modules_of_path(6)==[]

# In each quotient forget the labels of X, but count the actual labeled
# incidences. Evaluate the 1024 X-X assignments simultaneously with a
# symbolic chordless-path traversal. No optional edge is fixed heuristically.
xx = list(combinations(range(5),2))
universe = (1<<1024)-1
one = [sum(1<<s for s in range(1024) if (s>>e)&1) for e in range(10)]
degrees = [[sum((s>>e)&1 for e,p in enumerate(xx) if i in p)
            for i in range(5)] for s in range(1024)]

@lru_cache(None)
def quotient(k,rows):
    n = 17+k
    G = list(R)+[0]*(n-12)
    for i,row in enumerate(rows):
        for j in bits(B):
            edge(G,12+i,j)
        for j in bits(row):
            edge(G,12+i,17+j)
    possible = G.copy()
    pos = [[universe]*n for _ in range(n)]
    neg = [[universe]*32 for _ in range(n)]
    for e,(i,j) in enumerate(xx):
        a,b = 12+i,12+j
        edge(possible,a,b)
        pos[a][b] = pos[b][a] = one[e]
        for s in range(32):
            if s>>i&1:
                neg[b][s] &= ~one[e]
            if s>>j&1:
                neg[a][s] &= ~one[e]
    good = universe
    def dfs(i,d,av,oldx,assign):
        nonlocal good
        if d==6:
            good &= ~assign
            return
        newav = av & ~G[i]
        newx = oldx | ((1<<(i-12)) if 12<=i<17 else 0)
        for j in bits(av&possible[i]):
            t = assign & good & pos[i][j] & neg[j][oldx]
            if t:
                dfs(j,d+1,newav&~(1<<j),newx,t)
    for i in range(n):
        dfs(i,1,((1<<n)-1)^(1<<i),0,good)
    return good

@lru_cache(None)
def count_assignments(sizes,rows):
    good = quotient(len(sizes),rows)
    slack = [6-sum(sizes[j] for j in bits(row)) for row in rows]
    bounded = sum(all(t<=s for t,s in zip(degrees[m],slack)) for m in bits(good))
    return good.bit_count(),bounded

# D labels here are 0=v, 1,2=A, 3,4,5=Bgroup. The five 12-Y
# decisions and six cross-clique decisions specify its induced graph.
internal = [(0,i) for i in range(1,6)]+[(i,j) for i in (1,2) for j in (3,4,5)]
grouped = Counter()
for m in range(2048):
    A = [0]*6
    for i,j in ((1,2),(3,4),(3,5),(4,5)):
        edge(A,i,j)
    for e in bits(m):
        edge(A,*internal[e])
    cc = tuple(components(A,63))
    grouped[cc,5-(m&31).bit_count()] += 1

counts = defaultdict(Counter)
by_components = Counter()
for (cc,extra),number in grouped.items():
    sizes = tuple(c.bit_count() for c in cc)
    rowopts = []
    for i in range(5):
        forced = 1 | (2 if i==0 else 8 if i==1 else 0)
        required = sum(1<<j for j,c in enumerate(cc) if c&forced)
        rowopts.append([row for row in range(1<<len(cc)) if (row&required)==required])
    for rows,mult in Counter(tuple(sorted(x)) for x in product(*rowopts)).items():
        allfree,bounded = count_assignments(sizes,rows)
        counts[extra]["P6-free"] += number*mult*allfree
        counts[extra]["P6-free, Delta=10"] += number*mult*bounded
        by_components[len(cc),"P6-free"] += number*mult*allfree
        by_components[len(cc),"P6-free, Delta=10"] += number*mult*bounded
print("all labeled P6-free completions by |Y\\N(12)|",sorted((i,dict(x)) for i,x in counts.items()))
print("by number of D-components",sorted(by_components.items()))
print("total P6-free",sum(c["P6-free"] for c in counts.values()),"of which max degree 10",
      sum(c["P6-free, Delta=10"] for c in counts.values()),"quotient patterns",quotient.cache_info(),flush=True)

# Compare symbolic tests to independent DFS on uncontracted complete graphs,
# including nonuniform matrices and assignments containing an induced P6.
rng = random.Random(261036290)
cross = Counter()
for _ in range(500):
    A = F.copy()
    for i,j in combinations(D,2):
        if rng.randrange(2):
            edge(A,i,j)
    ds = sum(1<<j for j in D)
    cc = tuple(components(A,ds))
    rows = []
    uniform = True
    for i in X:
        row = 0
        for j,c in enumerate(cc):
            if rng.randrange(3) and not (A[i]&c):
                for v in bits(c):
                    edge(A,i,v)
            elif rng.randrange(4)==0:
                for v in bits(c):
                    if rng.randrange(2):
                        edge(A,i,v)
            if A[i]&c:
                row |= 1<<j
                if (A[i]&c)!=c:
                    uniform = False
        rows.append(row)
    for i,j in combinations(X,2):
        if rng.randrange(2):
            edge(A,i,j)
    perm = sorted(range(5),key=rows.__getitem__)
    s = sum(((A[13+perm[i]]>>(13+perm[j]))&1)<<e for e,(i,j) in enumerate(xx))
    predicted = uniform and bool((quotient(len(cc),tuple(rows[i] for i in perm))>>s)&1)
    actual = not has6(A)
    assert predicted==actual
    cross[uniform,actual] += 1
print("full-graph DFS cross-check (uniform,P6-free)",cross)

# Independently verify the common lower certificate and the two small
# component games used in a one-switch upper certificate.
pairs = list(combinations_with_replacement(range(23),2))
N = [a|1<<i for i,a in enumerate(F)]
safe = {p:4095 & ~(N[p[0]]|N[p[1]]) for p in pairs}
esc = [(R[r]|1<<r)&s for p,s in safe.items() for r in range(12) if r not in p]
assert all(safe.values()) and all(esc)
def small_game(A,s):
    vr = list(bits(s))
    n = {i:(A[i]|1<<i)&s for i in vr}
    moves = {p:{tuple(sorted((i,j))) for i in bits(n[p[0]]) for j in bits(n[p[1]])}
             for p in combinations_with_replacement(vr,2)}
    T = {p:s & ~(n[p[0]]|n[p[1]]) for p in moves}
    trace = []
    while True:
        trace.append(sum(a.bit_count() for a in T.values()))
        E = {p:sum(1<<r for r in vr if n[r]&m) for p,m in T.items()}
        new = T.copy()
        for p,opts in moves.items():
            for q in opts:
                new[p] &= E[q]
        if new==T:
            return trace
        T = new
print("common lower relation (#pairs,#states,#arbitrary-destination checks,min replies)",
      len(safe),sum(s.bit_count() for s in safe.values()),len(esc),min(s.bit_count() for s in esc))
print("R minus trace 85: two-roamer fixed point, entirely within R minus trace",small_game(R,4095^85))
print("trace 85 internal edges",sum((R[i]&85).bit_count() for i in bits(85))//2)
```
