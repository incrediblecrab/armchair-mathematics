```python
from itertools import combinations, permutations, product
from collections import Counter, deque
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# A decorated partial matching between two cyclically ordered sets.
# Type 0 identifies two whole satellite triangles at different attachment
# ports. Type 1 identifies their two non-port vertices, making a diamond.
def dihedral(n):
    return [tuple((a+s*i) % n for i in range(n))
            for a in range(n) for s in (1, -1)]

def supports(n, r):
    group = dihedral(n)
    out = []
    for S in combinations(range(n), r):
        images = [tuple(sorted(g[i] for i in S)) for g in group]
        if S == min(images):
            out.append((S, [g for g, T in zip(group, images) if T == S]))
    return out

def overlaps(m, n):
    for r in range(1, m+1):
        for L, LG in supports(m, r):
            for R, RG in supports(n, r):
                if m == n and L > R:
                    continue
                seen = set()
                for P in permutations(R):
                    for T in product(range(2), repeat=r):
                        key = tuple(zip(L, P, T))
                        if key in seen:
                            continue
                        for g in LG:
                            for h in RG:
                                image = tuple(sorted((g[i], h[j], t) for i,j,t in key))
                                seen.add(image)
                                if m == n and L == R:
                                    seen.add(tuple(sorted((j,i,t) for i,j,t in image)))
                        yield key

def host(m, n, key):
    adj = [set() for _ in range(m+n)]
    def edge(i,j):
        assert i != j and j not in adj[i]
        adj[i].add(j); adj[j].add(i)
    def fresh(k):
        x = len(adj)
        adj.extend(set() for _ in range(k))
        return list(range(x,x+k))
    def tri(x,y,z):
        edge(x,y); edge(y,z); edge(z,x)
    regions = [set(range(m)), set(range(m,m+n))]
    for base,k in [(0,m),(m,n)]:
        for i in range(k):
            edge(base+i,base+(i+1)%k)
    paired = set()
    for i,j,t in key:
        j += m
        if t == 0:
            x,y,z = fresh(3)
            tri(x,y,z); edge(i,x); edge(j,y)
            regions[0].update((x,y,z)); regions[1].update((x,y,z))
        else:
            x,y,z,w = fresh(4)
            tri(x,z,w); edge(y,z); edge(y,w); edge(i,x); edge(j,y)
            regions[0].update((x,z,w)); regions[1].update((y,z,w))
        paired.update((i,j))
    for i in range(m+n):
        if i not in paired:
            x,y,z = fresh(3)
            tri(x,y,z); edge(i,x)
            regions[int(i>=m)].update((x,y,z))
    assert max(map(len,adj)) <= 3
    return adj, regions

def test(adj, seeds):
    N = len(adj)
    def v(i,c): return 3*i+c+1
    def on(i): return 3*N+i+1
    abc = [[-on(i),v(i,0),v(i,1),v(i,2)] for i in range(N)]
    ban = []
    near = []
    for i in range(N):
        ds = {i:0}; q = deque([i])
        while q:
            u = q.popleft()
            if ds[u] == 3: continue
            for w in adj[u]:
                if w not in ds:
                    ds[w] = ds[u]+1; q.append(w)
        for j,d in ds.items():
            if j <= i: continue
            near.append((i,j,d)); ban.append([-(i+1),-(j+1)])
            for c,lim in enumerate((1,1,2)):
                if d <= lim: abc.append([-v(i,c),-v(j,c)])
    cuts = [sorted(S) for S in seeds]
    tries = 0
    with Solver(name='g4', bootstrap_with=abc) as A:
        for S in seeds:
            assert not A.solve(assumptions=[on(i) for i in sorted(S)])
        for k in range(1,N+1):
            bound = CardEnc.atmost(list(range(1,N+1)), bound=k, top_id=N,
                                    encoding=EncType.seqcounter).clauses
            with Solver(name='g4', bootstrap_with=ban+bound) as H:
                for S in cuts: H.add_clause([i+1 for i in S])
                while H.solve():
                    D = {x-1 for x in H.get_model() if 1 <= x <= N}
                    tries += 1
                    if A.solve(assumptions=[on(i) for i in range(N) if i not in D]):
                        M = set(A.get_model())
                        colors = [3 if i in D else next(c for c in range(3) if v(i,c) in M)
                                  for i in range(N)]
                        assert all(colors[i]!=colors[j] or d>(1,1,2,3)[colors[i]]
                                   for i,j,d in near)
                        assert len(D)==k
                        return k, tries, ''.join('ABCD'[c] for c in colors)
                    S = sorted(x-on(0) for x in A.get_core())
                    assert S and not (set(S)&D)
                    cuts.append(S); H.add_clause([i+1 for i in S])
            # An unbounded infeasibility check avoids exhausting irrelevant k.
            with Solver(name='g4', bootstrap_with=ban+[[i+1 for i in S] for S in cuts]) as H:
                if not H.solve():
                    for S in cuts:
                        assert not A.solve(assumptions=[on(i) for i in S])
                    return None, cuts, sorted((i,j) for i,a in enumerate(adj) for j in a if i<j)
    raise AssertionError

for m,n in ((3,3),(3,5),(3,7),(5,5),(5,7)):
    dist = Counter(); hardest = None; total_checks = 0
    for key in overlaps(m,n):
        adj,seeds = host(m,n,key)
        k,tries,w = test(adj,seeds)
        if k is None:
            print("COUNTEREXAMPLE", m,n,key,"edges",w,"ABC-unsat sets",tries,flush=True)
            raise SystemExit
        total_checks += tries; dist[k] += 1
        score = (k,tries)
        if hardest is None or score > hardest[0]:
            hardest = (score,key,w)
    print("cycles",m,n,"orbits",sum(dist.values()),"minimum-D histogram",dict(sorted(dist.items())),
          "complement checks",total_checks,"hardest (score, overlap, colouring)",hardest,flush=True)
```
