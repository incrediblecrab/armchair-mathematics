```python
from itertools import combinations, permutations
from collections import Counter
from functools import cache
from math import comb

def dot(x, y):
    return (x & y).bit_count() & 1

flags = [(u, h) for u in range(1, 8) for h in range(1, 8) if not dot(u, h)]
assert len(flags) == 21

def dual(gs):
    return tuple((h, u) for u, h in gs)

@cache
def perm(g):
    u, h = g
    return tuple((x ^ (u if dot(h, x) else 0)) - 1 for x in range(1, 8))

def connected(gs):
    seen = {0}
    queue = [0]
    for v in queue:
        for g in gs:
            w = perm(g)[v]
            if w not in seen:
                seen.add(w)
                queue.append(w)
    return len(seen) == 7

def colored_code(gs):
    adj = [[] for _ in range(7)]
    for i, g in enumerate(gs):
        for v, w in enumerate(perm(g)):
            if v < w:
                adj[v].append((i, w))
                adj[w].append((i, v))
    def root(v, p):
        return tuple(sorted((i, root(w, v)) for i, w in adj[v] if w != p))
    return min(root(v, -1) for v in range(7))

def expand(gs, rs):
    adj = [[] for _ in range(7)]
    def edge(v, w):
        adj[v].append(w)
        adj[w].append(v)
    for g, r in zip(gs, rs):
        for v, w in enumerate(perm(g)):
            if w < v:
                continue
            t = v
            for _ in range(r if v == w else 2*r - 1):
                z = len(adj)
                adj.append([])
                edge(t, z)
                t = z
            if v != w:
                edge(t, w)
    assert len(adj) == 1 + 7*sum(rs)
    assert sum(map(len, adj)) == 2*(len(adj)-1)
    return adj

def tree_code(adj):
    deg = list(map(len, adj))
    leaves = [v for v, d in enumerate(deg) if d == 1]
    left = len(adj)
    while left > 2:
        left -= len(leaves)
        nxt = []
        for v in leaves:
            for w in adj[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        leaves = nxt
    def root(v, p):
        return '(' + ''.join(sorted(root(w, v) for w in adj[v] if w != p)) + ')'
    return min(root(v, -1) for v in leaves)

N = 85
evaluations = [(3, 998244353), (7, 167772161)]
inv, D = {}, {}
for q, p in evaluations:
    factors = [(1-pow(q, k, p)) % p for k in range(1, N+1)]
    inv[q] = [0] + [pow(x, -1, p) for x in factors]
    D[q] = [1]
    for x in factors:
        D[q].append(D[q][-1]*x % p)

def stable_eval(adj, q, p):
    def root(v, parent):
        f = [0, 1]
        for w in adj[v]:
            if w == parent:
                continue
            g, s = root(w, v)
            h = [s] + [-x for x in g[1:]]
            t = [0]*(len(f)+len(h)-1)
            for i, x in enumerate(f[1:], 1):
                for j, y in enumerate(h):
                    t[i+j] += x*y
            f = [x % p for x in t]
        return f, sum(x*y for x, y in zip(f, inv[q])) % p
    return root(0, -1)[1]

def prefix(adj, K):
    # A base digit holds more than the number of unrestricted assignments
    # of total weight <= K, so truncated products have no low-digit carries.
    bits = comb(len(adj)+K, K).bit_length()
    mask = (1 << (bits*(K+1))) - 1
    digit = (1 << bits) - 1
    monomials = [1 << (bits*c) for c in range(K+1)]
    def root(v, parent):
        rows = monomials
        for w in adj[v]:
            if w != parent:
                child, total = root(w, v)
                rows = [(x*(total-y)) & mask for x, y in zip(rows, child)]
        return rows, sum(rows) & mask
    s = root(0, -1)[1]
    return [(s >> (bits*k)) & digit for k in range(K+1)]

def first_split(A, B):
    for K in (len(A)//2 + 12, len(A) + 10):
        x, y = prefix(A, K), prefix(B, K)
        for k, (s, t) in enumerate(zip(x, y)):
            if s != t:
                return k, x[:k+1], y[:k+1]
    return None

def numerator(s, n):
    t = s[:]
    for j in range(1, min(n+1, len(t))):
        for k in range(len(t)-1, j-1, -1):
            t[k] -= t[k-j]
    return t

seed = ((1, 2), (2, 4), (4, 1))
seed_rs = (1, 2, 3)
A, B = expand(seed, seed_rs), expand(dual(seed), seed_rs)
print("seed n, nonisomorphic:", len(A), tree_code(A) != tree_code(B))
for q, p in evaluations:
    print("seed q,p,S_point,S_line,D43:", q, p, stable_eval(A,q,p),
          stable_eval(B,q,p), D[q][43])
cut = first_split(A, B)
if cut:
    k, x, y = cut
    print("seed first split k; S coefficients; D43*S coefficients:",
          k, (x[k], y[k]), (numerator(x,43)[k], numerator(y,43)[k]), flush=True)
else:
    print("seed no split through weight 53", flush=True)

# Order the generators by increasing assigned length. Orient each comparison
# so M12*M23*M31=1, with Mij=h_i.u_j. Duality transposes M.
status, multiplicity, reps, codes = Counter(), Counter(), {}, {}
for triple in combinations(flags, 3):
    cp, cl = connected(triple), connected(dual(triple))
    status[cp, cl] += 1
    if not (cp and cl):
        continue
    for gs in permutations(triple):
        M = tuple(dot(h, u) for _, h in gs for u, _ in gs)
        forward = M[1]*M[5]*M[6]
        backward = M[3]*M[7]*M[2]
        assert forward + backward == 1
        if not forward:
            gs = dual(gs)
            M = tuple(dot(h, u) for _, h in gs for u, _ in gs)
        m = M[3] + 2*M[7] + 4*M[2]
        paircode = colored_code(gs), colored_code(dual(gs))
        assert codes.setdefault(m, paircode) == paircode
        reps.setdefault(m, gs)
        multiplicity[m] += 1

print("connectivity (point,line) by unordered triple:", sorted(status.items()))
print("ordered triples per normalized mask:", sorted(multiplicity.items()))
print("D85 at a,b:", [D[q][85] for q,p in evaluations])
print("rows: increasing lengths; mask -> (first unequal weight, point-minus-line coefficient)")

products = [1, 1]
ties = [0, 0]
seen_pairs = set()
iso = tested = 0
for rs in combinations(range(1, 6), 3):
    row = {}
    for m, gs in sorted(reps.items()):
        A, B = expand(gs, rs), expand(dual(gs), rs)
        ca, cb = tree_code(A), tree_code(B)
        if ca == cb:
            iso += multiplicity[m]
            row[m] = "isomorphic"
            continue
        tested += multiplicity[m]
        key = tuple(sorted((ca, cb)))
        new = key not in seen_pairs
        seen_pairs.add(key)
        residues = []
        for i, (q, p) in enumerate(evaluations):
            d = (stable_eval(A,q,p) - stable_eval(B,q,p)) % p
            residues.append(d)
            if new:
                ties[i] += (d == 0)
                products[i] = products[i]*d*d % p
        split = first_split(A, B)
        row[m] = (split[0], split[1][-1]-split[2][-1]) if split else None
        if not any(residues):
            print("TWO-EVALUATION TIE:", gs, rs, ca, cb, row[m])
            for adj in (A, B):
                print("edges:", [(v,w) for v,ns in enumerate(adj) for w in ns if v<w])
    print(rs, row, flush=True)

print("length-labelled isomorphic/nonisomorphic cases, distinct nonisomorphic pairs:",
      iso, tested, len(seen_pairs))
print("ties at each evaluation, products of squared differences over distinct pairs:",
      ties, products)
```
