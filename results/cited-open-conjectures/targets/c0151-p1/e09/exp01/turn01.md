```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
import networkx as nx
import sympy as sp

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def has_edge(H, s):
    return any(H[i] & s for i in bits(s))

def extend(parents):
    reps = defaultdict(list)
    seen = set()
    h = len(parents[0])
    allold = (1 << h) - 1
    for H in parents:
        for F in range(1 << h):
            d = F.bit_count()
            if 3*d > 2*(h+1):
                continue
            if any(H[i].bit_count() + ((F >> i) & 1) < d for i in range(h)):
                continue
            if any(not has_edge(H, F & H[i]) for i in bits(allold ^ F)):
                continue
            visited = set()
            def visit(T):
                if T in visited:
                    return
                visited.add(T)
                for i in bits(F):
                    for j in bits(F & T[i] & ~((2 << i)-1)):
                        common = F & T[i] & T[j]
                        if common:
                            k = next(bits(common))
                            for a,b in ((i,j),(i,k),(j,k)):
                                if min(T[a].bit_count(), T[b].bit_count()) < d:
                                    continue
                                U = list(T)
                                U[a] ^= 1 << b
                                U[b] ^= 1 << a
                                visit(tuple(U))
                            return
                U = tuple(x | (((F >> i) & 1) << h) for i,x in enumerate(T)) + (F,)
                if U in seen:
                    return
                seen.add(U)
                if any(not has_edge(U, U[i] & U[j])
                       for i,j in combinations(range(h+1),2) if not (U[i] >> j) & 1):
                    return
                deg = tuple(x.bit_count() for x in U)
                key = tuple(sorted((deg[i], tuple(sorted(deg[j] for j in bits(U[i]))))
                                   for i in range(h+1)))
                G = nx.Graph()
                G.add_nodes_from(range(h+1))
                G.add_edges_from((i,j) for i in range(h+1) for j in bits(U[i]) if j>i)
                if not any(nx.is_isomorphic(G,K) for _,K in reps[key]):
                    reps[key].append((U,G))
            visit(H)
    return [U for bucket in reps.values() for U,_ in bucket]

def three_colorable(H):
    n = len(H)
    @lru_cache(None)
    def independent(s):
        return not has_edge(H,s)
    for s in range(1 << (n-1), 1 << n):
        if not independent(s):
            continue
        rest = ((1 << n)-1) ^ s
        t = rest
        while True:
            if independent(t) and independent(rest ^ t):
                return True
            if not t:
                break
            t = (t-1) & rest
    return False

# For any saturated child, saturate the graph obtained by deleting a
# minimum-degree vertex. Every added edge lies in its former neighborhood.
# Conversely that neighborhood must be made triangle-free before reattachment.
parents = [(0,)]
for n in range(2,11):
    parents = extend(parents)
    print("order", n, "saturated isomorphism classes", len(parents), flush=True)
cores = [H for H in parents if len(set(H)) == 10 and not three_colorable(H)]
print("twin-free non-3-colorable:", len(cores), flush=True)

def graph(H):
    G = nx.Graph()
    G.add_nodes_from(range(len(H)))
    G.add_edges_from((i,j) for i in range(len(H)) for j in bits(H[i]) if j>i)
    return G

def bareiss(a):
    n = len(a)
    sign = prev = 1
    for k in range(n-1):
        if not a[k][k]:
            r = next((r for r in range(k+1,n) if a[r][k]), None)
            if r is None:
                return 0
            a[k],a[r] = a[r],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            v = a[i][k]
            for j in range(k+1,n):
                a[i][j] = (pivot*a[i][j] - v*a[k][j]) // prev
        prev = pivot
    return sign*a[-1][-1]

known = [nx.from_graph6_bytes(s) for s in (b"I@UmfZr~_", b"I?LT]^u}W")]
u = (2,3,5,7,11,13,17,19,23,29)
prod = [1]*1024
for s in range(1,1024):
    b = s & -s
    prod[s] = prod[s^b]*u[b.bit_length()-1]
for H in cores:
    G = graph(H)
    terms = defaultdict(int)
    deriv = [[0]*10 for _ in range(11)]
    for s in range(1,1024):
        I = list(bits(s))
        coeff = (-1)**len(I) * bareiss([[(H[i]>>j)&1 for j in I] for i in I])
        if coeff:
            k = len(I)
            terms[k] += 1
            for i in I:
                deriv[k][i] += coeff * (prod[s]//u[i])
    degrees = sorted(terms)
    J = sp.Matrix([[deriv[k][i]-deriv[k][9] for i in range(9)] for k in degrees])
    tag = ["I@UmfZr~_", "I?LT]^u}W"]
    print(nx.to_graph6_bytes(G,header=False).decode().strip(),
          "log match", next((tag[i] for i,K in enumerate(known) if nx.is_isomorphic(G,K)), "-"),
          "degrees", degrees, "terms", sum(terms.values()),
          "simplex rank at normalized primes", J.rank(), flush=True)
```
