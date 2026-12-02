```python
from itertools import permutations, combinations, product
from collections import Counter
import numpy as np
from pysat.solvers import Minisat22

V = range(6)
R = (1, 1, 2, 3)
P = [12**i for i in V]

def canon(c):
    k = c.index(min(c))
    a = c[k:] + c[:k]
    return min(a, a[:1] + a[:0:-1])

orders = [sorted({canon(c) for c in permutations(set(V)-{i})}) for i in V]
act = np.empty((6,12,720), dtype=np.int32)
for h,p in enumerate(permutations(V)):
    for i in V:
        for k,c in enumerate(orders[i]):
            j = p[i]
            act[i,k,h] = P[j]*orders[j].index(canon(tuple(p[x] for x in c)))

def var(v,c):
    return 4*v+c+1

def atmost1(xs):
    return [[-a,-b] for a,b in combinations(xs,2)]

base = []
for v in range(30):
    xs = [var(v,c) for c in range(4)]
    base += [xs] + atmost1(xs)
special = [[var(5*i+k,c) for k in range(5) for c in (2,3)] for i in V]
base += special
single = [atmost1(row) for row in special]

def graph(rows):
    adj = [(5*i+(k-1)%5, 5*i+(k+1)%5, 5*j+rows[j].index(i))
           for i,row in enumerate(rows) for k,j in enumerate(row)]
    ds, clauses = [], base.copy()
    for u in range(30):
        d = [-1]*30
        d[u] = 0
        q = [u]
        for x in q:
            for y in adj[x]:
                if d[y] < 0:
                    d[y] = d[x]+1
                    q.append(y)
        assert len(q) == 30
        ds.append(d)
        for v in range(u):
            for c,r in enumerate(R):
                if d[v] <= r:
                    clauses.append([-var(v,c),-var(u,c)])
    return adj, ds, clauses

# Each bit is one of the 64 assignments of the six representatives to
# colours 2 and 3. Precompute exactly which bits each distance permits.
pairs = list(combinations(V,2))
allbits = (1<<64)-1
permit = {}
for i,j in pairs:
    for d in range(1,5):
        permit[i,j,d] = sum(1<<m for m in range(64)
                            if ((m>>i)^(m>>j))&1 or d > 2+((m>>i)&1))

def transversal_counts(adj,ds):
    # Independent exhaustive check, without SAT, of the restricted failure.
    # Return counts passing bipartiteness, passing the distance split, and both.
    nb = npack = both = 0
    for H in product(*(range(5*i,5*i+5) for i in V)):
        side = [-1]*30
        for v in H:
            side[v] = 2
        bip = True
        for u in range(30):
            if side[u] != -1:
                continue
            q = [u]
            side[u] = 0
            for v in q:
                for w in adj[v]:
                    if side[w] == -1:
                        side[w] = 1-side[v]
                        q.append(w)
                    elif side[w] == side[v]:
                        bip = False
                        break
                if not bip:
                    break
            if not bip:
                break
        mask = allbits
        for i,j in pairs:
            mask &= permit[i,j,min(4,ds[H[i]][H[j]])]
            if not mask:
                break
        nb += bip
        npack += bool(mask)
        both += bip and bool(mask)
    return nb, npack, both

marked = np.zeros(12**6, dtype=bool)
hist, weighted = Counter(), Counter()
for t in range(12**6):
    if marked[t]:
        continue
    digits = [t//p%12 for p in P]
    orb = np.unique(sum(act[i,digits[i]] for i in V))
    assert orb[0] == t and not marked[orb].any()
    marked[orb] = True
    rows = tuple(orders[i][digits[i]] for i in V)
    adj,ds,cnf = graph(rows)
    # A true guard forbids a double hit at this pentagon.
    guards = [121+i for i in V]
    guarded = [cl+[-guards[i]] for i in V for cl in single[i]]
    with Minisat22(bootstrap_with=cnf+guarded) as s:
        if s.solve(assumptions=guards):
            hist[6] += 1
            weighted[6] += len(orb)
            continue
        b,p,both = transversal_counts(adj,ds)
        assert both == 0
        for n in range(1,7):
            found = False
            for D in combinations(V,n):
                if s.solve(assumptions=[guards[i] if i not in D else -guards[i] for i in V]):
                    model = set(s.get_model())
                    C = [next(c for c in range(4) if var(v,c) in model) for v in range(30)]
                    hits = [sum(c>=2 for c in C[5*i:5*i+5]) for i in V]
                    assert sorted(hits) == [1]*(6-n)+[2]*n
                    mins = tuple(min((ds[u][v] for u,v in combinations(range(30),2)
                                      if C[u]==C[v]==c), default=31) for c in range(4))
                    assert all(m>r for m,r in zip(mins,R))
                    found = True
                    break
            if found:
                break
        assert found
        hist[6+n] += 1
        weighted[6+n] += len(orb)
        print("id/orbit:", t,len(orb), "transversals (bip,pack,both):",(b,p,both),
              "min hits:",6+n, "orders:"," ".join("".join(map(str,row)) for row in rows),
              "witness:"," ".join("".join(map(str,C[5*i:5*i+5])) for i in V),
              "distances:",mins, flush=True)

assert marked.all() and sum(weighted.values()) == 12**6
print("minimum packing-coloured vertices -> (orbit count, labelled count):",
      {k:(hist[k],weighted[k]) for k in sorted(hist)})
```
