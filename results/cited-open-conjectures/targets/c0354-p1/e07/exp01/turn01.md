```python
from math import comb
from itertools import combinations_with_replacement
import numpy as np

d = 7
I = [(a, h-a) for h in range(4) for a in range(h+1)]
prefix = [[(s & ((1 << j)-1)).bit_count() for j in range(8)]
          for s in range(128)]
peak = [[max(prefix[s][j] + prefix[t][j] - j for j in range(8))
         for t in range(128)] for s in range(128)]

def compatible(u, v):
    a, s, b = u
    c, t, e = v
    return peak[s][t] >= max(a+c, s.bit_count()+t.bit_count()+b+e-d)

V = [(a, s, b) for a, b in I for s in range(128)
     if compatible((a, s, b), (a, s, b))]
N = len(V)
closed = [1 << i for i in range(N)]
for i, u in enumerate(V):
    for j in range(i):
        if compatible(u, V[j]):
            closed[i] |= 1 << j
            closed[j] |= 1 << i

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

# A maximal clique contains all or none of each equal-closed-neighborhood class.
groups = {}
for i, mask in enumerate(closed):
    groups[mask] = groups.get(mask, 0) | (1 << i)
members = list(groups.values())
adj = [sum(1 << j for j, g in enumerate(members) if i != j and mask & g)
       for i, mask in enumerate(groups)]
# Base 256 suffices: for each (a,b) there are only 128 possible traces.
monomial = [1 << (8*I.index((a, b))) for a, s, b in V]
group_weight = [sum(monomial[i] for i in bits(g)) for g in members]
print("vertices, edges, twin classes:", N,
      (sum(m.bit_count() for m in closed)-N)//2, len(groups), flush=True)

representative = {}
nmax = 0

def bk(P, X, R, W):
    global nmax
    if not P:
        if not X:
            nmax += 1
            representative.setdefault(W, R)
        return
    best = P.bit_count()+1
    for u in bits(P | X):
        branch = P & ~adj[u]
        k = branch.bit_count()
        if k < best:
            best, candidates = k, branch
            if k <= 1:
                break
    for v in bits(candidates):
        bit = 1 << v
        bk(P & adj[v], X & adj[v], R | members[v], W + group_weight[v])
        P ^= bit
        X |= bit

bk((1 << len(groups))-1, 0, 0, 0)
keys = list(representative)
C = np.array([[(w >> (8*i)) & 255 for i in range(len(I))] for w in keys],
             dtype=np.int64)
print("maximal cliques, distinct weight polynomials:", nmax, len(keys), flush=True)
print("coefficient order:", I)

def basis(p, q):
    return [comb(p, a)*comb(q, b) for a, b in I]

def L(m, r):
    return sum(comb(m, i) for i in range(r+1))

def products(p, q):
    return [2*L(p+2*r, r)*L(q+2*(3-r), 3-r) for r in range(4)]

def check_point(p, q, verbose=False):
    prods = products(p, q)
    B = max(prods)
    weights = C @ np.array(basis(p, q), dtype=np.int64)
    k = int(weights.argmax())
    M = int(weights[k])
    if verbose:
        print("point", (p, q), "four product counts", prods,
              "max W", M, "number of tight polynomials", int((weights == B).sum()))
    assert M >= B
    if M > B:
        T = [V[i] for i in bits(representative[keys[k]])
             if V[i][0] <= p and V[i][2] <= q]
        ones, zeros = p+q+d, p+q+d
        for u, v in combinations_with_replacement(T, 2):
            assert compatible(u, v)
            a, s, b = u
            c, t, e = v
            ones = min(ones, max(0, p-a-c)+(s&t).bit_count()+max(0, b+e-q))
            zeros = min(zeros, max(0, a+c-p)+d-(s|t).bit_count()+max(0, q-b-e))
        lifted = sum(comb(p, a)*comb(q, b) for a, s, b in T)
        assert ones >= p and zeros >= q and lifted == M
        print("STRICT WIN: n,p,q =", (p+q+d, p, q), "lifted,B =", (lifted, B),
              "minimum common ones,zeros =", (ones, zeros))
        print("types (first omissions, middle mask with label 1 at bit 0, last inclusions):", T)
        raise SystemExit

check_point(1, 2, True)
check_point(2, 5, True)

# Each domain has (p,q) = origin + x*dx + y*dy, x,y >= 0.
domains = [
    ("q>=3p",          (1, 3), (1, 3), (0, 1), 0),
    ("lower e=0",      (1, 1), (1, 3), (1, 1), 1),
    ("lower e=1,y>=1", (2, 3), (1, 3), (1, 1), 1),
    ("q=3p-1,p>=3",    (3, 8), (1, 3), (0, 0), 1),
]

def certificate(name, origin, dx, dy, split):
    J = [(i, j) for i, j in I if dy != (0, 0) or j == 0]
    def point(x, y):
        return (origin[0]+x*dx[0]+y*dy[0], origin[1]+x*dx[1]+y*dy[1])
    values = {}
    for x, y in J:
        p, q = point(x, y)
        prods = products(p, q)
        assert prods[split] == max(prods), (name, p, q, prods)
        values[x, y] = (prods[split], basis(p, q))
    cols = []
    for i, j in J:
        D, row = 0, [0]*len(I)
        for x in range(i+1):
            for y in range(j+1):
                sign = (-1)**(i+j-x-y)*comb(i, x)*comb(j, y)
                B, v = values[x, y]
                D += sign*B
                for h, z in enumerate(v):
                    row[h] += sign*z
        # Check the arithmetic bound before using machine integers.
        assert abs(D) + 128*sum(map(abs, row)) < 2**63
        cols.append(D - C @ np.array(row, dtype=np.int64))
    coeff = np.column_stack(cols)
    minima = coeff.min(axis=0).tolist()
    bad = np.flatnonzero(coeff.min(axis=1) < 0)
    print(name, "orders", J, "component minima", minima,
          "identically tight", int((coeff == 0).all(axis=1).sum()),
          "uncertified", len(bad), flush=True)
    if len(bad):
        k = int(bad[0])
        print("first unresolved W:", C[k].tolist(), "gap coefficients:", coeff[k].tolist())
        for x in range(13):
            for y in range(13 if dy != (0, 0) else 1):
                check_point(*point(x, y))
    return len(bad)

unresolved = sum(certificate(*domain) for domain in domains)
print("unresolved polynomial-domain pairs:", unresolved)
```
