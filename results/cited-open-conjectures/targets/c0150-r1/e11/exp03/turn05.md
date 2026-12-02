```python
from collections import Counter
from functools import cache
from itertools import combinations, islice
from math import comb, prod
import networkx as nx
import sympy as sp

P = 998244353
q = sp.Symbol("q")
one = sp.Poly(1, q)
D = [one]
for j in range(1, 13):
    D.append(D[-1] * sp.Poly(1-q**j, q))

@cache
def cleared(parts):
    return D[sum(parts)].exquo(prod((sp.Poly(1-q**j, q) for j in parts), start=one))

def sites(H):
    @cache
    def code(v, par):
        return tuple(sorted(code(w, v) for w in H[v] if w != par))
    return {code(v, None): v for v in H}

# Independent of the packed recurrence: enumerate actual edge subsets and
# mark the component containing the site, leaving all other components unmarked.
def cut_profiles(H, roots):
    m, edges = len(H), list(H.edges())
    out = {v: Counter() for v in roots}
    for mask in range(1 << len(edges)):
        parent = list(range(m))
        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for i, (a, b) in enumerate(edges):
            if mask >> i & 1:
                parent[find(a)] = find(b)
        sizes = Counter(find(v) for v in H)
        parts = sorted(sizes.values())
        sign = (-1)**mask.bit_count()
        for v in roots:
            j = sizes[find(v)]
            a = parts.copy()
            a.remove(j)
            out[v][j, tuple(a)] += sign
    return out

def leading(m, a, b):
    diff = a.copy()
    diff.subtract(b)
    for j in range(m, 0, -1):
        f = sum((c*cleared(parts) for (i, parts), c in diff.items() if i == j and c),
                start=sp.Poly(0, q))
        if f:
            return j, f
    return None

small_hosts = small_pairs = zero = 0
exceptions = []
for m in range(1, 8):
    for H in ([nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)):
        small_hosts += 1
        roots = list(sites(H).values())
        C = cut_profiles(H, roots)
        for u, v in combinations(roots, 2):
            small_pairs += 1
            hit = leading(m, C[u], C[v])
            if hit is None:
                zero += 1
                continue
            d, f = hit
            k = m-d
            assert f.degree() <= k*(k-1)//2
            # phi(r) <= 15 implies r/phi(r) <= 210/48.
            for t in range(22-m, k+1):
                exceptions.append((m, u, v, t, "small R"))
            for r in range(max(m+1, d+22-m), 1+210*f.degree()//48):
                if sp.totient(r) <= f.degree() and not f.rem(sp.Poly(sp.cyclotomic_poly(r,q),q)):
                    exceptions.append((m, u, v, r-d, "factor"))
print("orders 1-7: hosts, site pairs, zero differences, exceptions:",
      small_hosts, small_pairs, zero, exceptions)

# Hardest order-12 host: independently recover its leading coefficient,
# then test every exceptional forest directly from proper colorings.
H = next(islice(nx.nonisomorphic_trees(12), 302, None))
u, v = 1, 0
C = cut_profiles(H, [u, v])
d, f = leading(12, C[u], C[v])
print("order-12 example: edges, sites, d, (D_(12-d) b_d)(2):",
      sorted(tuple(sorted(e)) for e in H.edges()), (u,v), d, int(f.eval(2)))
assert d == 2

W = 36
bits = comb(W+21,21).bit_length()+1
mask = (1 << (bits*(W+1))) - 1
digit = (1 << bits) - 1
@cache
def colored(tree):
    vals = [1 << (bits*c) for c in range(W+1)]
    for child in tree:
        g = colored(child)
        total = sum(g) & mask
        vals = [(a*(total-b)) & mask for a,b in zip(vals,g)]
    return tuple(vals)

def code_at(root):
    def rec(v, par):
        return tuple(sorted(rec(w, v) for w in H[v] if w!=par))
    return rec(root, None)

levels = [[()]]
for t in range(1,11):
    levels.append([(g,)+tail for s in range(1,t+1) for g in levels[s-1]
                   for tail in levels[t-s] if not tail or g<=tail[0]])
assert len(set(levels[10])) == len(levels[10]) == 1842
left, right = code_at(u), code_at(v)
hist = Counter()
hard = None
for graft in levels[10]:
    a = sum(colored(tuple(sorted(left+graft)))) & mask
    b = sum(colored(tuple(sorted(right+graft)))) & mask
    delta = a ^ b
    if not delta:
        hist[">36"] += 1
        continue
    w = ((delta & -delta).bit_length()-1)//bits
    hist[w] += 1
    if hard is None or w > hard[0]:
        hard = (w, (a >> (w*bits)) & digit, (b >> (w*bits)) & digit, graft)
print("order-22 direct stable coloring check: first unequal weight -> forest count:",
      dict(hist), "deepest example (w,count_u,count_v,forest):", hard)

hosts = [23,47,106,235,551,1301,3159,7741,19320,48629]
pairs = [259,796,2279,6732,19364,56390,162614,471265,1361270,3941131]
counts = [1842,33462,35950,33156,4766,1026720,36894,1438,3827136,4239015,
          2467036,251650,276300,290726,124860,65946,8976780,12522000,
          15673580,14722994,291195,82890]
squares = [237408643,645865739,733679824,277888422,926175546,888500691,
           185432871,128758373,138504730,500043588,523007718,668797681,
           181495522,286139309,612930260,424950768,809961590,29499876,
           995998348,402193773,129297567,38442675]
print("orders 1-17: hosts, pairs of site orbits, finite graft comparisons, global Delta(3):",
      small_hosts+sum(hosts), small_pairs+sum(pairs), sum(counts), prod(squares)%P)
```
