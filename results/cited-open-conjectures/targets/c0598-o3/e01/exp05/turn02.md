```python
from itertools import combinations_with_replacement as multisets
from functools import lru_cache

def canon(col):
    rename = {}
    return tuple(rename.setdefault(x, len(rename)) for x in col)

@lru_cache(None)
def parts(m, q):
    if m == 1:
        return ((0,),)
    return tuple(p + (a,) for p in parts(m-1, q)
                 for a in range(min(q, max(p)+2)))

def game(d, q, edges, c):
    # An orbit is the sorted multiset of restricted-growth column types.
    # Label order: c cops, then robber. Cops may coincide.
    m = c + 1
    P = parts(m, q)
    ix = {p:i for i,p in enumerate(P)}
    H = list(multisets(range(len(P)), d))
    ids = {h:i for i,h in enumerate(H)}
    allstates = set(range(len(H)))
    def project(h, table):
        return tuple(sorted(table[t] for t in h))

    # Existential single-token moves on the last label. A joint old/new
    # histogram is both necessary and sufficient for an edge of the quotient.
    J = parts(m+1, q)
    old = [ix[p[:-1]] for p in J]
    new = [ix[canon(p[:-2] + p[-1:])] for p in J]
    delta = [int(p[-1] != p[-2]) for p in J]
    last = [{i} for i in range(len(H))]
    for j in multisets(range(len(J)), d):
        if sum(delta[t] for t in j) in edges:
            a = ids[project(j, old)]
            b = ids[project(j, new)]
            last[a].add(b)
            last[b].add(a)

    # Moving another label is conjugate to moving the last label.
    swap = []
    for z in range(c):
        perm = list(range(m))
        perm[z], perm[-1] = perm[-1], perm[z]
        table = [ix[canon(tuple(p[t] for t in perm))] for p in P]
        swap.append([ids[project(h, table)] for h in H])
    hit = {i for i,h in enumerate(H)
           if any(all(P[t][z] == P[t][-1] for t in h) for z in range(c))}
    # Project onto the initial cop tuple to respect cops-then-robber setup.
    pc = parts(c, q)
    ic = {p:i for i,p in enumerate(pc)}
    drop = [ic[p[:-1]] for p in P]
    start = [project(h, drop) for h in H]
    setups = set(start)

    C = hit.copy()
    sizes = [len(C)]
    first = None
    while True:
        bad = {start[i] for i in allstates - C}
        if len(bad) < len(setups) and first is None:
            first = len(sizes)-1
        # A robber-to-move state is won if captured already, or if *all*
        # replies (pass included) lead into C. Cops' stages are existential.
        X = hit | {i for i,ns in enumerate(last) if ns <= C}
        for perm in reversed(swap):
            Y = {perm[i] for i in X}
            X = {i for i in allstates if not last[perm[i]].isdisjoint(Y)}
        assert C <= X
        if X == C:
            break
        C = X
        sizes.append(len(C))
    return first, sizes, len(H)-len(C), len(bad), len(setups)

for s,d,q in [(2,2,2),(2,3,2),(2,3,3),(2,4,2),
              (3,3,2),(3,3,3),(3,4,2),(3,5,2),
              (4,4,2),(4,5,2)]:
    for c in (1,2,3):
        first, sizes, escape, bad, setups = game(d,q,{1,s},c)
        print((s,d,q), "cops", c, "cop-attractor orbit counts", sizes,
              "robber-region size", escape, "bad setups", (bad,setups),
              "optimal worst-case cop turns", first, flush=True)
        if first is not None:
            break
    else:
        print("THREE-COP EVASION", (s,d,q), flush=True)
print("For d=s=2 every two distinct words are adjacent: c=1 for all q.")
```
