```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb
import networkx as nx

K = 5
types = [(m, s) for m in range(1, 8)
         for s in range(1 + int(m in (3, 6, 7)))]
def label(T):
    return tuple(str(m) + ("s" if s else "") for m, s in T)

# Terminal potentials, pinned at o=0. Every vertex of the full polar
# is integral by the spanning-tree minor property of arc incidence.
Y = [(a, b) for a in range(-2, 2) for b in range(-1, a+2)]
assert len(Y) == 10 and (0, 0) in Y
hexagon = [(c, f) for c in (-1, 0, 1) for f in (-1, 0, 1) if abs(c-f) <= 1]
bits = (2*K).bit_length()
mask = (1 << bits) - 1

@lru_cache(None)
def local(t):
    m, s = t
    fibers = [[(c, f) for c, f in hexagon
               if (not m & 1 or b-c <= 1)
               and (not m & 2 or (f if s else c)-a <= 1)
               and (not m & 4 or max(c-b, a-c) <= 1)] for a, b in Y]
    assert all(fibers)
    tab = [Counter() for _ in range(K+1)]
    for p in range(-K, K+1):
        for q in range(-K, K+1):
            ell = max(abs(p), abs(q), abs(p+q))
            if ell > K:
                continue
            H = [max(p*c+q*f for c, f in F) for F in fibers]
            assert H[Y.index((0, 0))] == ell
            # Encode the nonnegative support deficits. When local
            # lengths sum to <= K no digit can exceed 2K; no carries.
            key = sum((ell-h) << (j*bits) for j, h in enumerate(H))
            tab[ell][key] += 1
    return tab

def extend(prev, t):
    out = [Counter() for _ in range(K+1)]
    for ell, D in enumerate(prev):
        for j, E in enumerate(local(t)[:K+1-ell]):
            target = out[ell+j]
            for z, count in D.items():
                for w, mult in E.items():
                    target[z+w] += count*mult
    return out

dots = [tuple(a*u+b*v for a, b in Y)
        for u in range(-K, K+1) for v in range(-K, K+1)]
@lru_cache(None)
def terminal(key):
    delta = [(key >> (j*bits)) & mask for j in range(len(Y))]
    hist = [0]*(K+1)
    for row in dots:
        r = max(x-dy for x, dy in zip(row, delta))
        assert r >= 0
        if r <= K:
            hist[r] += 1
    for j in range(1, K+1):
        hist[j] += hist[j-1]
    return hist

def profile(D, n):
    d, kmax = 2*n+2, n+1
    L = [0]*(kmax+1)
    for ell, F in enumerate(D[:kmax+1]):
        for key, mult in F.items():
            B = terminal(key)
            for k in range(ell, kmax+1):
                L[k] += mult*B[k-ell]
    h, g = [], []
    for i in range(kmax+1):
        h.append(sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1)))
        g.append(h[i]-sum(comb(d-2*j,i-j)*g[j] for j in range(i)))
    return tuple(L), tuple(h+h[-2::-1]), tuple(g)

def arcs(T):
    A = {(0,1), (1,2), (2,0)}
    for i,(m,s) in enumerate(T):
        c, f = 3+2*i, 4+2*i
        A.update(permutations((0,c,f),2))
        if m & 1: A.add((c,2))
        if m & 2: A.add((1,f if s else c))
        if m & 4: A.update(((2,c),(c,1)))
    return [None]+sorted(A)

def obstruction(C,A):
    adj, cycles = defaultdict(list), []
    for j in C:
        if j == 0: continue
        u,v = A[j]
        stack, pot = [u], {u:0}
        while stack:
            w = stack.pop()
            for z,dt in adj[w]:
                if z not in pot:
                    pot[z] = pot[w]+dt
                    stack.append(z)
        if v in pot:
            cycles.append(abs(1-pot[v]))
        else:
            adj[u].append((v,1))
            adj[v].append((u,-1))
    if len(cycles)>1 or (cycles and (0 in C or cycles[0]==0)):
        return "dependent"
    if cycles and cycles[0]>1:
        return "index "+str(cycles[0])

def forced(T):
    A = arcs(T)
    e = [0]+[16**j for j in range(2*len(T)+2)]
    V = [0]+[e[v]-e[u] for u,v in A[1:]]
    pairs = list(combinations_with_replacement(range(len(A)),2))
    cnt = Counter(V[i]+V[j] for i,j in pairs)
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,j in pairs if i!=j and cnt[V[i]+V[j]]==1)
    for C in nx.find_cliques(G):
        if obstruction(C,A):
            C = sorted(C)
            for j in C[:]:
                D = [i for i in C if i!=j]
                if obstruction(D,A): C=D
            return obstruction(C,A), tuple(A[i] for i in C)
    return "passes", ()

rows = defaultdict(list)
empty = [Counter({0:1})]+[Counter() for _ in range(K)]
def visit(T, start, D):
    n = len(T)
    if n >= 2:
        L,h,g = profile(D,n)
        rows[n].append((g,label(T),L,h))
        if min(g)<0:
            print("NEGATIVE",n,label(T),L,h,g,forced(T),flush=True)
    if n < 4:
        for i in range(start,len(types)):
            visit(T+(types[i],),i,extend(D,types[i]))
visit((),0,empty)
for n in (2,3,4):
    R=rows[n]
    print("n",n,"multisets",len(R),"distinct gamma",len({r[0] for r in R}),
          "negative",sum(min(r[0])<0 for r in R),
          "zero but nonnegative",sum(min(r[0])==0 for r in R))
    print("ranges",[(min(r[0][j] for r in R),max(r[0][j] for r in R))
                    for j in range(1,n+2)])
    print("smallest positive top",
          min((r for r in R if r[0][-1]>0),key=lambda r:(r[0][-1],r[0],r[1])))
print("distinct terminal tables",terminal.cache_info().currsize)
```
