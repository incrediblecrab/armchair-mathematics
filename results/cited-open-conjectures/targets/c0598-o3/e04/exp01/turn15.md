```python
from itertools import combinations, combinations_with_replacement, islice
from collections import Counter
from time import monotonic
import base64, zlib
import numpy as np
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Minisat22

# Start from the opposite side of the search: a certified four-cop graph
# on 19 vertices. SAT may add arbitrary chords, and at orders 20 and 21
# arbitrary new vertices. The original seed edges alone stay mandatory.
start = monotonic()
end = start + 255

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths(A,k,allowed=None):
    if allowed is None:
        allowed = (1<<len(A))-1
    def ext(p,avail):
        if len(p)==k:
            if p[0]<p[-1]:
                yield p
            return
        u = p[-1]
        for v in bits(A[u]&avail):
            yield from ext(p+(v,),avail&~A[u]&~(1<<v))
    for u in bits(allowed):
        yield from ext((u,),allowed&~(1<<u))

def game(A,k):
    n = len(A)
    full = (1<<n)-1
    D = [a|(1<<i) for i,a in enumerate(A)]
    nb = [list(bits(d)) for d in D]
    E = np.full((n,)*k,full,dtype=np.uint32)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        E &= np.array([full^d for d in D],dtype=np.uint32).reshape(dims)
    ix = tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    h = []
    while True:
        canonical = E[ix]
        h.append(sum(int(m).bit_count() for m in canonical))
        R = np.zeros_like(E)
        for u,d in enumerate(D):
            R |= np.where(E & np.uint32(1<<u),np.uint32(d),np.uint32(0))
        for i in range(k):
            T = np.moveaxis(R,i,0)
            U = np.empty_like(T)
            for u,ns in enumerate(nb):
                U[u] = np.bitwise_and.reduce(T[ns],axis=0)
            R = np.moveaxis(U,0,i)
        F = E&R
        if np.array_equal(E,F):
            return canonical,tuple(h)
        E = F

def seed():
    V = range(19)
    pairs = list(combinations(V,2))
    E = {p:i+1 for i,p in enumerate(pairs)}
    def e(u,v):
        return E[min(u,v),max(u,v)]
    with Minisat22() as s:
        top = len(pairs)
        for u in V:
            enc = CardEnc.equals([e(u,v) for v in V if u!=v],bound=4,top_id=top)
            s.append_formula(enc.clauses)
            top = enc.nv
        for u in range(1,5):
            s.add_clause([e(0,u)])
            for j in range(3):
                s.add_clause([e(u,5+3*(u-1)+j)])
        for v in (5,8,11):
            s.add_clause([e(17,v)])
        for a,b,c in combinations(V,3):
            s.add_clause([-e(a,b),-e(b,c),-e(a,c)])
        for a,b,c,d in combinations(V,4):
            for u,v,w in ((b,c,d),(b,d,c),(c,b,d)):
                s.add_clause([-e(a,u),-e(u,v),-e(v,w),-e(w,a)])
        assert s.solve()
        model = s.get_model()
        A = [0]*19
        for (u,v),z in E.items():
            if model[z-1]>0:
                A[u] |= 1<<v
                A[v] |= 1<<u
    assert all(a.bit_count()==4 for a in A)
    assert all(not A[u]&A[v] for u,v in pairs if A[u]>>v&1)
    assert all((A[u]&A[v]).bit_count()<=1 for u,v in pairs)
    return A

B = seed()
E3,h3 = game(B,3)
E4,h4 = game(B,4)
p6 = list(paths(B,6))
assert np.all(E3!=0) and np.any(E4==0) and p6
print("FOUR_COP_SEED","adjacency_masks",B,"induced_P6_count",len(p6),
      "first_induced_P6",p6[0],"3cop_rounds",h3,"3cop_covered_openings",len(E3),
      "4cop_rounds",h4,"4cop_covered_openings",int(np.count_nonzero(E4)),flush=True)

def getnx(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((u,v) for u,a in enumerate(A) for v in bits(a) if v>u)
    return G

def chordal(A,S):
    while S:
        for u in bits(S):
            N = A[u]&S
            if all(N&~(A[v]|(1<<v))==0 for v in bits(N)):
                S ^= 1<<u
                break
        else:
            return False
    return True

class Alloc:
    def __init__(self,t):
        self.t = t
    def var(self):
        self.t += 1
        return self.t

def search(n,missing,deadline):
    base = B[:]+[0]*(n-19)
    for u,v in missing:
        base[u] ^= 1<<v
        base[v] ^= 1<<u
    V = range(n)
    pairs = list(combinations(V,2))
    e = [[0]*n for _ in V]
    for i,(u,v) in enumerate(pairs,1):
        e[u][v] = e[v][u] = i
    pool = Alloc(len(pairs))
    full = (1<<n)-1
    BD = [a|(1<<i) for i,a in enumerate(base)]
    stats = Counter()
    seen = {}
    finished = False
    with Minisat22() as s:
        add = s.add_clause
        for u,v in pairs:
            if base[u]>>v&1:
                add([e[u][v]])
        for u,v in missing:
            add([-e[u][v]])
        if n>19:
            for u in range(19,n):
                add([e[u][v] for v in V if u!=v])
        # Every induced path already in the mandatory subgraph must
        # acquire a chord. Further P6s using optional edges are cut lazily.
        for p in paths(base,6):
            add([e[p[i]][p[j]] for i,j in combinations(range(6),2) if j>i+1])
            stats["mandatory_P6_cuts"] += 1

        # A hole outside every pair needs at least four common nonneighbors.
        # These indicators also encode non-domination of all triples.
        z = {}
        for u,v in pairs:
            outside = full&~(BD[u]|BD[v])
            opts = []
            for w in bits(outside):
                q = z[u,v,w] = pool.var()
                add([-q,-e[u][w]])
                add([-q,-e[v][w]])
                add([q,e[u][w],e[v][w]])
                opts.append(q)
            if len(opts)<4:
                add([])
            else:
                enc = CardEnc.atleast(opts,bound=4,top_id=pool.t)
                pool.t = max(pool.t,enc.nv)
                s.append_formula(enc.clauses)
        for u,v,w in combinations(V,3):
            opts = []
            for r in bits(full&~(BD[u]|BD[v]|BD[w])):
                q = pool.var()
                add([-q,z[u,v,r]])
                add([-q,-e[w][r]])
                opts.append(q)
            add(opts)

        # Realize *some* signed induced witness in a residue. Positions
        # have disjoint chosen vertices; selectors for different guards
        # may refer to exactly the same vertices.
        def witness(gs,cycle):
            gmask = 0
            for u in gs:
                gmask |= BD[u]
            verts = list(bits(full&~gmask))
            lengths = (4,5,6) if cycle else (5,)
            L = max(lengths)
            pos = [{v:pool.var() for v in verts} for _ in range(L)]
            choose = {k:pool.var() for k in lengths}
            add(list(choose.values()))
            for i in range(L):
                for k,sw in choose.items():
                    if i<k:
                        add([-sw]+list(pos[i].values()))
                for v,x in pos[i].items():
                    for g in gs:
                        add([-x,-e[g][v]])
                    for j in range(i):
                        add([-x,-pos[j][v]])
            for i in range(L-1):
                for v in verts:
                    a = pool.var()
                    for w,x in pos[i].items():
                        if w==v:
                            add([-x,-a])
                        else:
                            add([-x,-a,e[w][v]])
                            add([-x,a,-e[w][v]])
                    for j in range(i+1,L):
                        for k,sw in choose.items():
                            if j<k:
                                yes = j==i+1 or (cycle and i==0 and j==k-1)
                                add([-sw,-pos[j][v],a if yes else -a])

        # Pin the avoider (the required P5 itself has variable positions).
        witness((0,),False)
        singles = {0}
        holes = set()
        s.set_phases([-e[u][v] for u,v in pairs if not base[u]>>v&1])
        while monotonic()<deadline:
            s.conf_budget(1600)
            res = s.solve_limited()
            if res is None:
                stats["conflict_budget_returns"] += 1
                continue
            if not res:
                finished = True
                break
            M = s.get_model()
            A = [0]*n
            for u,v in pairs:
                if M[e[u][v]-1]>0:
                    A[u] |= 1<<v
                    A[v] |= 1<<u
            stats["models"] += 1
            D = [a|(1<<i) for i,a in enumerate(A)]
            bad = list(islice(paths(A,6),180))
            for p in bad:
                add([-e[p[i]][p[j]] if j==i+1 else e[p[i]][p[j]]
                     for i,j in combinations(range(6),2)])
            stats["other_P6_cuts"] += len(bad)
            # Even in a model containing P6, chordal residues certainly
            # lack every permitted hole. Add their full witness constraints.
            deficient = [((full&~(D[u]|D[v])).bit_count(),(u,v)) for u,v in pairs
                         if (u,v) not in holes and chordal(A,full&~(D[u]|D[v]))]
            for _,g in sorted(deficient)[:2]:
                witness(g,True)
                holes.add(g)
            if deficient or bad:
                continue
            ds = [u for u in V if u not in singles and next(paths(A,5,full&~D[u]),None) is None]
            for u in ds[:2]:
                witness((u,),False)
                singles.add(u)
            if ds:
                continue
            G = getnx(A)
            if not nx.is_connected(G):
                for T in nx.connected_components(G):
                    add([e[u][v] for u in T for v in V if v not in T])
                continue
            assert all(not chordal(A,full&~(D[u]|D[v])) for u,v in pairs)
            assert all(next(paths(A,5,full&~d),None) is not None for d in D)
            assert all((a|b|c)!=full for a,b,c in combinations(D,3))
            key = tuple(sorted(d for _,d in G.degree()))
            bucket = seen.setdefault(key,[])
            add([-e[u][v] if A[u]>>v&1 else e[u][v] for u,v in pairs])
            if any(nx.is_isomorphic(G,F) for F in bucket):
                continue
            bucket.append(G)
            E,h = game(A,3)
            stats["surviving_classes"] += 1
            if np.all(E!=0):
                print("COUNTEREXAMPLE","n",n,"adjacency",[list(bits(a)) for a in A],
                      "induced_P6",len(bad),"rounds",h,"all_openings",len(E),
                      "min_starts",min(int(x).bit_count() for x in E),
                      "closed_masks_uint32le_sorted_triples_zlib_b85",
                      base64.b85encode(zlib.compress(E.astype("<u4").tobytes())).decode(),flush=True)
                return True
    print("ORDER",n,"missing_seed_edges",missing,
          "EXHAUSTED_EXACT_SUPERGRAPH_BRANCH" if finished else "TIMEOUT",
          "counts",dict(stats),"pair_witness_encodings",len(holes),
          "single_witness_encodings",len(singles),"elapsed",round(monotonic()-start,1),flush=True)
    return False

G0 = getnx(B)
autos = list(nx.algorithms.isomorphism.GraphMatcher(G0,G0).isomorphisms_iter())
edgeorbs = set()
for u,v in G0.edges():
    edgeorbs.add(min(tuple(sorted((p[u],p[v]))) for p in autos))
print("one_deleted_seed_edge_orbit_representatives",sorted(edgeorbs),flush=True)
cases = [(19,[]),(20,[]),(21,[])]+[(19,[e]) for e in sorted(edgeorbs)]
for j,(n,missing) in enumerate(cases):
    left = end-monotonic()
    if left<=0:
        break
    budget = min(left,55 if j<3 else left/(len(cases)-j))
    if search(n,missing,monotonic()+budget):
        break
```
