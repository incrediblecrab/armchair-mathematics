```python
from itertools import combinations, product
from collections import Counter

def block(k, role):
    n = {"T":4, "O":6, "W":6}[k]
    V = tuple(range(n))
    if k == "W":
        F = [(0,i,1+i%5) for i in range(1,6)]
        E = {tuple(sorted(e)) for f in F for e in combinations(f,2)}
    else:
        E = {e for e in combinations(V,2) if k == "T" or e[1]-e[0] != 3}
        F = [f for f in combinations(V,3) if all(e in E for e in combinations(f,2))]
    P = {"triangle":(0,1,2), "edge":(0,1), "root":()}[role]
    if P:
        F.remove((0,1,2))
    if k != "W" and role != "triangle":
        V = tuple(v for v in V if v != 2)
        F = [tuple(v for v in f if v != 2) for f in F]
    N = {v:tuple(u for u in V if tuple(sorted((u,v))) in E) for v in V}
    return V,N,F,P

def mask(colors):
    return sum(1<<a for a in set(colors))

def leaf_table(V,N,P):
    # Full exact leaf table, including non-rainbow port assignments.
    rows = set()
    for x in product(range(4), repeat=len(V)):
        c = dict(zip(V,x))
        if all(mask(c[u] for u in N[v]).bit_count() >= min(3,len(N[v]))
               for v in V if v not in P):
            rows.add((tuple(c[v] for v in P),
                      tuple((mask(c[u] for u in N[v] if u not in P),
                             min(3,sum(u not in P for u in N[v]))) for v in P)))
    return rows

def closure(k,role):
    V,N,F,P = block(k,role)
    if P:
        rows = leaf_table(V,N,P)
        print(k,role,"full leaf rows",len(rows))
    fixed = dict(zip(P,range(len(P)))) if P else {V[0]:0}
    free = [v for v in V if v not in fixed]
    cmaps = []
    for x in product(range(4),repeat=len(free)):
        c = fixed | dict(zip(free,x))
        cmaps.append((c,{v:mask(c[u] for u in N[v]) for v in V}))
    hist, failures = Counter(), []
    for h in range(1<<len(F)):
        if k=="W" and h.bit_count()!=3:
            continue
        selected = [s for i,s in enumerate(F) if h>>i & 1]
        tri = [s for s in selected if len(s)==3]
        edge = [s for s in selected if len(s)==2]
        covered = set().union(*tri)
        # Exact capped total: base degree >=2; every live attachment
        # adds at least one strictly interior neighbor to each of its ports.
        assert min(map(len,N.values())) >= 2
        degree = {v:min(3,len(N[v])+sum(v in s for s in selected)) for v in V}
        good = 0
        for c,base in cmaps:
            if any(len({c[v] for v in s}) != len(s) for s in selected):
                continue
            for supply in product(*[set(range(4))-{c[u],c[v]} for u,v in edge]):
                seen = base.copy()
                for s,a in zip(edge,supply):
                    for v in s:
                        seen[v] |= 1<<a
                # A rainbow triangle child guarantees >=3 colors to each
                # of its corners, not necessarily a common missing color.
                if any(v not in covered and seen[v].bit_count()<degree[v]
                       for v in V if v not in P):
                    continue
                if role=="triangle" and any(v not in covered and
                        not (seen[v] & ~mask(c[u] for u in P if u!=v)) for v in P):
                    continue
                # Both edge ports must see 2 strictly inside. We do not
                # rely on any unspecified color from triangle children.
                if role=="edge" and any(not seen[v]&4 for v in P):
                    continue
                good += 1
                break
        hist[good] += 1
        if good==0:
            failures.append(h)
    print(k,role,"subsets",sum(hist.values()),"failures",failures,
          "local witness histogram",dict(sorted(hist.items())))

for k in ("T","O"):
    for role in ("triangle","edge","root"):
        closure(k,role)
closure("W","root")
```
