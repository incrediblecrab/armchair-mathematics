```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx
import sympy as S

# Check identities for a certificate independent of the shape of the half H.
N, e, f, L, t, q, tail = S.symbols("N e f L t q tail")
m = 2*e + 2*f
trE2, trO2 = 2*e + 6*f, 2*e - 2*f
assert S.expand(trE2 + trO2 - 2*m) == 0
assert S.expand((trE2-N+1) + (trO2+N-1) - 2*m) == 0
assert S.expand((L-2)**2 + 5 - 2*L - (L-3)**2) == 0
assert S.expand(L**2 + t**2 + tail - 2*L*(t+1)
                - ((L-t)**2 + tail - 2*L)) == 0
print("Verified trace cancellation for the odd branch and square identity for the even branch.")

# Independently check the stronger m > lambda_1*(lambda_2+1) on every
# labelled choice of one/two marked disjoint edges in each atlas half n<=5.
x = S.symbols("x")
eps = S.Rational(1, 10**12)

@lru_cache(None)
def spectrum(ep, op):
    polys = [S.Poly.from_list(list(p), gens=x) for p in (ep, op)]
    roots = S.polys.polytools.intervals(polys, eps=eps, strict=True)
    spec = [[], []]
    for j, (interval, multiplicities) in enumerate(roots):
        for block, count in multiplicities.items():
            spec[block].extend([(j, interval)]*count)
    E, O = spec
    assert E[-1][0] > O[-1][0]
    second = max(E[-2], O[-1])
    branch = ("odd" if O[-1][0] > E[-2][0] else
              "even" if O[-1][0] < E[-2][0] else "tie")
    return E[-1][1], second[1], branch

counts = Counter()
even_example = None
for H in nx.graph_atlas_g():
    n = len(H)
    if not 2 <= n <= 5 or not nx.is_connected(H):
        continue
    edges = list(H.edges())
    A = S.zeros(n)
    for i, j in edges:
        A[i,j] = A[j,i] = 1
    for nf in (1, 2):
        for F in combinations(edges, nf):
            if len(set(v for edge in F for v in edge)) != 2*nf:
                continue
            B = S.zeros(n)
            for i, j in F:
                B[i,j] = B[j,i] = 1
            E, O = A+B, A-B
            ep, op = (tuple(M.charpoly(x).all_coeffs()) for M in (E, O))
            Li, ti, branch = spectrum(ep, op)
            full_m = 2*(len(edges)+nf)
            assert full_m > Li[1]*(ti[1]+1)
            counts[nf,branch] += 1
            if branch == "even" and even_example is None:
                even_example = (n, edges, F, S.factor(E.charpoly(x).as_expr()),
                                S.factor(O.charpoly(x).as_expr()))
print("Certified counts by (number marked, source of lambda_2):",
      sorted(counts.items()))
print("First example requiring the even branch (n, H edges, F, even/odd polynomials):",
      even_example)
```
