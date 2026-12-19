```python
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

# Certificate audit only; the forty SAT trials are complete.
rows = [
    (19,15722,913,857,None), (20,10505,507,487,411),
    (21,10428,334,323,237), (22,8118,92,92,82),
    (23,7733,40,38,30), (24,10307,274,261,247),
    (25,6499,636,545,511), (26,6257,560,476,449)
]
print("connected model visits, P6-free, survive (0,0,1), known no-dom3:",
      [sum(r[i] for r in rows if r[i] is not None) for i in range(1,5)],
      "(no-dom3 not recorded at 19)", flush=True)

objects = [
    [17050146,15929605,16834698,2365204,4278312,9602193,4555392,2627940,
     16834698,10109001,4278312,9602193,16834698,15929605,2365204,2627940,
     17310802,17050146,10109001,4555392,17050146,16834698,17310802,17050146,15929605],
    [18973730,10355013,37834890,18522132,44045608,4481233,18973730,3804708,
     76306,29409664,4481233,29409664,18522132,44045608,3804708,33823305,
     10355013,37834890,18973730,37834890,37834890,4481233,3804708,76306,
     33823305,18522132]
]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def union(rows,indices):
    result = 0
    for v in indices:
        result |= rows[v]
    return result

for A in objects:
    n = len(A)
    V = range(n)
    full = (1<<n)-1
    B = [a | 1<<u for u,a in enumerate(A)]
    assert all(not (a>>u & 1) and a<=full for u,a in enumerate(A))
    assert all((A[u]>>v & 1)==(A[v]>>u & 1) for u,v in combinations(V,2))
    reached = 1
    while (new:=union(B,bits(reached)))!=reached:
        reached = new
    assert reached==full
    p6 = 0
    for U in combinations(V,6):
        S = sum(1<<u for u in U)
        if sorted((A[u]&S).bit_count() for u in U)==[1,1,2,2,2,2]:
            seen = 1<<U[0]
            while (new:=union(B,bits(seen))&S)!=seen:
                seen = new
            p6 += seen==S
    assert p6==0

    groups = defaultdict(list)
    for u,a in enumerate(A):
        groups[a].append(u)
    groups = list(groups.values())
    label_order = list(combinations(range(5),2))
    root_labels = [(0,2),(1,3),(0,4),(1,2),(0,3),(1,4)]
    assert len(groups)==10 and [g[0] for g in groups[:6]]==list(range(6))
    for tail in permutations(p for p in label_order if p not in root_labels):
        labels = root_labels+list(tail)
        vertex_label = {u:p for p,g in zip(labels,groups) for u in g}
        if all(bool(A[u]>>v & 1)==set(vertex_label[u]).isdisjoint(vertex_label[v])
               for u,v in combinations(V,2)):
            break
    else:
        raise AssertionError("not a rooted independent Petersen blow-up")
    sizes = {p:len(g) for p,g in zip(labels,groups)}
    gamma = next(d for d in range(1,n+1)
                 if any(union(B,C)==full for C in combinations(V,d)))

    # Recompute the two-cop evasion fixed point using explicit moves of unordered cops.
    pairs = list(combinations_with_replacement(V,2))
    safe = {C:full ^ union(B,C) for C in pairs}
    succ = {C:{tuple(sorted(D)) for D in product(*(bits(B[c]) for c in C))} for C in pairs}
    F = safe.copy()
    while True:
        reply = {D:union(B,bits(f)) for D,f in F.items()}
        G = {}
        for C in pairs:
            f = safe[C]
            for D in succ[C]:
                f &= reply[D]
            G[C] = f
        if G==F:
            break
        F = G
    assert all(F.values())

    # Test every triple directly and identify precisely which ones win by turn two.
    tris = list(combinations_with_replacement(V,3))
    predicted = {frozenset(q for q in label_order if set(p).isdisjoint(q)) for p in label_order}
    wins = 0
    for C in tris:
        f = full ^ union(B,C)
        for D in product(*(bits(B[c]) for c in C)):
            away = full ^ union(B,D)
            f &= union(B,bits(away))
            if not f:
                break
        assert (f==0)==(frozenset(vertex_label[c] for c in C) in predicted)
        wins += not f
        if C==(0,0,1):
            root_safe = tuple(bits(f))
    print("order",n,"P6 count",p6,"of",comb(n,6),"gamma",gamma,
          "Petersen blow-up sizes in lexicographic 2-subset order",[sizes[p] for p in label_order],
          "two-cop evasion (placements,states,min,max)",
          (len(pairs),sum(f.bit_count() for f in F.values()),
           min(f.bit_count() for f in F.values()),max(f.bit_count() for f in F.values())),
          "winning opening triples",wins,"of",len(tris),
          "all and only triples on the three neighbor classes of one Petersen vertex",
          "surviving robber starts against (0,0,1)",root_safe,flush=True)
```
