```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb
import networkx as nx

def cores(h):
    # Deleting the leaves of a core gives a subcubic tree on its h hubs.
    for H in nx.nonisomorphic_trees(h):
        if max(dict(H.degree()).values()) > 3:
            continue
        E = list(H.edges())
        nxt = h
        for v in range(h):
            for _ in range(3 - H.degree(v)):
                E.append((v, nxt))
                nxt += 1
        assert nxt == 2*h + 2
        yield tuple(sorted(tuple(sorted(e)) for e in E))

def expanded_code(E, long_edges, L):
    g = [[] for _ in range(len(E) + 1)]
    for i, (u, v) in enumerate(E):
        for _ in range(L - 1 + (i in long_edges)):
            w = len(g)
            g.append([u])
            g[u].append(w)
            u = w
        g[u].append(v)
        g[v].append(u)
    deg = list(map(len, g))
    leaves = [v for v, d in enumerate(deg) if d == 1]
    remaining = len(g)
    while remaining > 2:
        remaining -= len(leaves)
        nxt = []
        for v in leaves:
            for w in g[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        leaves = nxt
    def rooted(v, parent):
        return tuple(sorted(rooted(w, v) for w in g[v] if w != parent))
    return min(rooted(v, -1) for v in leaves)

def evaluator(W, modulus):
    # A[k] leaves the root component of size k unweighted.
    # Omitting the child edge closes the child; selecting it merges the two open components.
    @cache
    def dp(tree):
        A = [0, 1]
        for branch in tree:
            B, closed = dp(branch)
            C = [0] * (len(A) + len(B) - 1)
            for i in range(1, len(A)):
                C[i] += A[i] * closed
                for j in range(1, len(B)):
                    C[i+j] += A[i] * B[j]
            A = [c % modulus for c in C]
        return A, sum(a*w for a, w in zip(A, W)) % modulus
    return dp

P = 2**127 - 1
N = 95
assert all(pow(2, k, P) != 1 for k in range(1, N+1))
# Product of these weights supplies (-1)^|S| for the selected edges.
stable = evaluator([0] + [
    (-1)**(k-1) * pow(1 - pow(2, k, P), -1, P) % P
    for k in range(1, N+1)
], P)

# Independent local probe: t=q-1, G(t)=(-t)^n F(1+t).
# Its component weight is t^(k-1)/[k]_(1+t). All denominators are 101-adic units.
# A split in digit d bounds the first unequal rational Taylor order above by d;
# a tied digit alone is NOT a certificate of rational coefficient equality.
p, precision = 101, 64
M = p**precision
local = evaluator([0] + [
    pow(p, k-1, M) * pow(((1+p)**k - 1)//p, -1, M) % M
    for k in range(1, N+1)
], M)

for h in (4, 5, 6):
    EE = list(cores(h))
    print("h, core count:", h, len(EE), flush=True)
    for L in (3, 5, 7):
        n = (2*h + 1)*L + 4
        reps = {}
        for ci, E in enumerate(EE):
            for I in combinations(range(len(E)), 3):
                code = expanded_code(E, I, L)
                reps.setdefault(code, (ci, I))
        by_residue = defaultdict(list)
        local_values = []
        for code, rep in reps.items():
            r = stable(code)[1]
            by_residue[r].append(rep)
            local_values.append((local(code)[1], rep, r))
        rs = sorted(by_residue)
        disc = 1
        for i, r in enumerate(rs):
            for s in rs[:i]:
                disc = disc * (r-s) % P
        disc = disc*disc % P if len(rs) == len(reps) else 0
        print("h,L,n,raw,trees,residues,discriminant_mod_P:",
              h, L, n, len(EE)*comb(2*h+1, 3), len(reps), len(rs), disc)
        for r, group in by_residue.items():
            if len(group) > 1:
                print("STABLE TIE", r, [(EE[ci], I) for ci, I in group])
        profile = []
        previous = 1
        last_group = local_values
        for d in range(precision):
            groups = defaultdict(list)
            for row in local_values:
                groups[row[0] % (p**(d+1))].append(row)
            if len(groups) != previous:
                profile.append((d, len(groups)))
                previous = len(groups)
            nontrivial = [group for group in groups.values() if len(group) > 1]
            if not nontrivial:
                break
            last_group = nontrivial[0]
        print("101-adic (digit, cumulative classes):", profile)
        if len(last_group) >= 2:
            print("deep pair (core edges, zero-based long indices, F residue):",
                  [(EE[ci], I, r) for _, (ci, I), r in last_group[:2]])
        print(flush=True)
        stable.cache_clear()
        local.cache_clear()
```
