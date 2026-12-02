```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import lcm
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

n = 9
V = tuple(range(n))
chords = [(a, b) for a, b in combinations(V, 2) if 1 < b-a < n-1]
bit = {e: 1 << j for j, e in enumerate(chords)}

@cache
def triang(a, b):
    if b-a <= 1:
        return (0,)
    return tuple(x | y | bit.get((a,k), 0) | bit.get((k,b), 0)
                 for k in range(a+1, b)
                 for x in triang(a,k) for y in triang(k,b))

T = sorted(triang(0,8))
assert len(T) == len(set(T)) == 429 and all(t.bit_count() == 6 for t in T)
fans = [sum(bit[e] for e in chords if i in e) for i in V]
ears = [bit[tuple(sorted(((i-1)%n, (i+1)%n)))] for i in V]
assert set(fans) <= set(T)
assert all(sum(bool(t & e) for t in T) == 132 for e in ears)
N = sorted(set(T)-set(fans))
for i in V:
    assert all(bool(t & fans[i]) == (not bool(t & ears[i])) for t in N)
    assert all(bool(fans[i] & fans[j]) == ((i-j)%n not in (1,8)) for j in V)

G = nx.Graph()
G.add_nodes_from(N)
G.add_edges_from((s,t) for s,t in combinations(N,2) if not s & t)
D = [tuple((a+d*i)%n for i in V) for a in V for d in (1,-1)]
action = []
for p in D:
    images = [bit[tuple(sorted((p[a],p[b])))] for a,b in chords]
    action.append({t: sum(im for j,im in enumerate(images) if (t >> j)&1) for t in N})

cases = {}
for r in range(5):
    for I in combinations(V,r):
        if any((i+1)%n in I for i in I):
            continue
        key = min(tuple(sorted(p[i] for i in I)) for p in D)
        cases[key] = cases.get(key,0)+1
assert sum(cases.values()) == 76

def integerize(x):
    x = np.maximum(0., x)
    den = 1
    for v in x[x > 1e-10]:
        den = lcm(den, Fraction(float(v)).limit_denominator(10000).denominator)
        if den > 10**7:
            den = 10**7
            break
    return den, np.rint(den*x).astype(np.int64)

print("triangulations",len(T),"nonfans",len(N),"fan-set orbits",len(cases), flush=True)
for I, mult in cases.items():
    S = [t for t in N if all(t & fans[i] for i in I)]
    H = G.subgraph(S)
    stab = [k for k,p in enumerate(D) if tuple(sorted(p[i] for i in I)) == I]
    oid, sizes = {}, []
    for t in S:
        if t not in oid:
            orbit = sorted({action[k][t] for k in stab})
            j = len(sizes)
            sizes.append(len(orbit))
            oid.update((s,j) for s in orbit)
    assert set(oid) == set(S)
    b = np.array(sizes, dtype=np.int64)
    m = len(b)

    # A column type is the multiset of triangulation-orbit IDs in a clique.
    # A unit weight is spread evenly over stabilizer images of that clique.
    types = {(j,) for j in range(m)}
    count = 0
    for c in nx.find_cliques(H):
        types.add(tuple(sorted(oid[t] for t in c)))
        count += 1
    types = sorted(types, key=lambda a:(len(a),a))
    rr = np.repeat(np.arange(len(types)), [len(a) for a in types])
    cc = np.fromiter((j for a in types for j in a), dtype=int)
    A = csr_matrix((np.ones(len(cc),dtype=np.int64),(rr,cc)),shape=(len(types),m))
    assert types[:m] == [(j,) for j in range(m)]

    active = np.zeros(len(types),dtype=bool)
    active[:m] = True
    for iteration in range(120):
        idx = np.flatnonzero(active)
        M = A[idx]
        lp = linprog(np.ones(len(idx)), A_ub=-M.T, b_ub=-b, method="highs-ds")
        assert lp.success, lp.message
        y = np.maximum(0., -lp.ineqlin.marginals)
        price = A @ y
        bad = np.flatnonzero((price > 1+1e-8) & ~active)
        if not len(bad):
            break
        if len(bad) > 400:
            bad = bad[np.argsort(-price[bad],kind="stable")[:400]]
        active[bad] = True

    # Certify BOTH sides by integer arithmetic, independently of solver tolerances.
    den,w = integerize(lp.x)
    deficits = np.maximum(0,den*b-M.T@w)
    w[:m] += deficits
    assert (M.T@w >= den*b).all() and (w >= 0).all()
    upper = Fraction(int(w.sum()),den)
    dy,z = integerize(y)
    lower = Fraction(int(b@z),max(dy,int((A@z).max())))
    assert lower <= upper
    cert = [(types[int(k)],int(v)) for k,v in zip(idx,w) if v]
    digest = hashlib.sha256(repr((den,cert)).encode()).hexdigest()[:16]
    target = 133-len(I)
    print("I",I,"multiplicity",mult,"survivors",len(S),"edges",H.number_of_edges(),
          "maximal_cliques",count,"clique_types",len(types),"LP_rounds",iteration+1,
          "exact_cover_interval",str(lower),str(upper),"target",target,
          "status",("EXCLUDED" if upper < target else "BINARY_DECISION_NEEDED"),
          "cover_terms",len(cert),"certificate_digest",digest,flush=True)
```
