```python
from itertools import combinations, permutations, product
from collections import Counter

# Explicit six-row lift: two bidirected triangles per column, on rows
# 0,1,2 and 3,4,5. The five heavy row pairs form a bipartite path.
H = [(0,3), (1,3), (1,4), (2,4), (2,5)]
print("Six-row experiment: triangle cells; row pair (u,v) with offset d"
      " means (i,u)->(i+d mod L,v) for every i.", flush=True)

def experiment(L, offsets):
    n = 6*L
    V = range(n)
    sets = [()] + [(x,) for x in V] + list(combinations(V, 2))
    ALL = (1 << len(sets)) - 1
    live = [ALL ^ sum(1 << j for j,s in enumerate(sets) if x in s) for x in V]
    cell = [2*(x//6) + (x%6 >= 3) for x in V]
    def edges(u,v,d):
        ans = []
        for i in range(L):
            a,b = 6*i+u, 6*((i+d)%L)+v
            ans.append((cell[a],cell[b],live[a]&live[b]))
        return ans
    cache = {(u,v,d): edges(u,v,d) for u in range(6) for v in range(6)
             for d in offsets}
    # Each surviving triangle is nonempty and strongly connected, even after
    # either permitted deletion. Reachability on cells is therefore exact.
    def reach(arcs, root, skip=-1, target=-1):
        seen = [0]*(2*L)
        seen[root] = ALL
        while True:
            changed = False
            for j,(a,b,ok) in enumerate(arcs):
                if j == skip: continue
                new = seen[b] | (seen[a] & ok)
                if new != seen[b]:
                    seen[b] = new
                    changed = True
            if (target >= 0 and seen[target] == ALL) or not changed:
                return seen

    hist = Counter()
    best = None
    nonzero = [d for d in offsets if d != 0]
    for r,c in product(range(3),range(3,6)):
        for heads in permutations([x for x in range(3) if x != r]):
            Q = list(zip([x for x in range(3,6) if x != c], heads))
            pairs = H + [(0,r),(c,5)] + Q
            for ds in product(offsets,repeat=6):
                for dr,dc in product(nonzero,repeat=2):
                    # First heavy offset is zero; the last two ds are Q offsets.
                    shifts = (0,) + ds[:4] + (dr,dc) + ds[4:]
                    types = list(zip(pairs,shifts))
                    arcs = [e for ((u,v),d) in types for e in cache[u,v,d]]
                    strong = all(x == ALL for x in reach(arcs,0))
                    if strong:
                        strong = all(x == ALL for x in
                                     reach([(b,a,m) for a,b,m in arcs],0))
                    cert = {}
                    for t,((u,v),d) in enumerate(types[:5]):
                        j = t*L
                        a,b,ok = arcs[j]
                        w = ok & ~reach(arcs,a,j,b)[b]
                        if w:
                            cert[t] = sets[(w & -w).bit_length()-1]
                    score = len(cert)
                    hist[strong,score] += 1
                    if strong and (best is None or score > best[0]):
                        best = score, types, cert
                    if strong and score == 5:
                        E = {(6*i+u,6*i+v) for i in range(L)
                             for u,v in permutations(range(6),2) if u//3 == v//3}
                        E.update((6*i+u,6*((i+d)%L)+v) for (u,v),d in types
                                 for i in range(L))
                        out = [{v for a,v in E if a == u} for u in V]
                        inc = [{a for a,v in E if v == u} for u in V]
                        def bfs(A,root,S,ban=None):
                            seen,stack = {root},[root]
                            while stack:
                                a = stack.pop()
                                for b in A[a]:
                                    if b not in S and b not in seen and (a,b) != ban:
                                        seen.add(b); stack.append(b)
                            return seen
                        for S in sets:
                            root = next(x for x in V if x not in S)
                            assert len(bfs(out,root,S)) == len(bfs(inc,root,S)) == n-len(S)
                        witness = {}
                        for u,v in sorted(E):
                            S = next(S for S in sets if u not in S and v not in S
                                     and v not in bfs(out,u,S,(u,v)))
                            witness[u,v] = S
                        deg = Counter((len(inc[x]),len(out[x])) for x in V)
                        assert (3,3) not in deg and len(E) == 21*L
                        print("VERIFIED", L, types, "degrees(in,out)",deg,
                              "intact tests",len(sets),"all arc witnesses",witness)
                        return True
    print("L",L,"offsets",offsets,"tested",sum(hist.values()),
          "joint histogram (intact, separated heavy types):",sorted(hist.items()),
          "best intact (score, row pairs with offsets, witnesses indexed 0..4):",
          best,flush=True)
    return False

for L,offsets in [(2,(0,1)), (3,(0,1,2)), (4,(0,1)), (5,(0,1))]:
    if experiment(L,offsets):
        break
```
