```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from math import comb
from time import monotonic
import base64, zlib
import numpy as np
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Minisat22

# Search entire edge-edit balls, not just modifications incident to one
# vertex. Each flip can independently add a missing edge or delete an edge.
# Order 19: one singleton Petersen bag, nine double bags.
# Order 20: ten double bags. Order 21: one triple bag, nine double bags.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths(A,k):
    full = (1<<len(A))-1
    def ext(p,avail):
        if len(p)==k:
            if p[0]<p[-1]:
                yield p
            return
        u = p[-1]
        for v in bits(A[u]&avail):
            yield from ext(p+(v,),avail&~A[u]&~(1<<v))
    for u in range(len(A)):
        yield from ext((u,),full^(1<<u))

def masks(A):
    P = [sum(1<<v for v in p) for p in paths(A,5)]
    H = set()
    for k in (3,4,5):
        for p in paths(A,k):
            if min(p)!=p[0]:
                continue
            m = sum(1<<v for v in p)
            w = A[p[0]] & A[p[-1]] & ~m
            for u in p[1:-1]:
                w &= ~A[u]
            for u in bits(w):
                if u>p[1]:
                    H.add(m|(1<<u))
    return P,sorted(H)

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

def colex(e,r):
    if r==0:
        yield ()
    else:
        for j in range(r-1,e):
            for f in colex(j,r-1):
                yield f+(j,)

def make(n):
    labels = list(combinations(range(5),2))
    bags,proj = [],[]
    for i in range(10):
        s = 2 if i else n-18
        bags.append(list(range(len(proj),len(proj)+s)))
        proj.extend([i]*s)
    A = [sum(1<<v for v,j in enumerate(proj) if not set(labels[i])&set(labels[j]))
         for i in proj]
    edges = list(combinations(range(n),2))
    ei = {ab:j for j,ab in enumerate(edges)}
    gen = []
    for bag in bags:
        for a,b in zip(bag,bag[1:]):
            p = list(range(n))
            p[a],p[b] = b,a
            gen.append(p)
    for j in range(4):
        if n!=20 and j==1:
            continue
        p = list(range(5))
        p[j],p[j+1] = p[j+1],p[j]
        s = [labels.index(tuple(sorted((p[a],p[b])))) for a,b in labels]
        gen.append([b for i in s for b in bags[i]])
    actions = [tuple(ei[tuple(sorted((p[u],p[v])))] for u,v in edges) for p in gen]
    assert all(all(bool(A[u]>>v&1)==bool(A[p[u]]>>p[v]&1) for u,v in edges)
               for p in gen)
    assert next(paths(A,6),None) is None
    return A,edges,ei,actions

def classify(A):
    n = len(A)
    full = (1<<n)-1
    seen = f = 1
    while f:
        q = 0
        for u in bits(f):
            q |= A[u]
        f = q & ~seen
        seen |= f
    if seen!=full:
        return "disconnected",None
    D = [a|(1<<i) for i,a in enumerate(A)]
    if any((x|y|z)==full for x,y,z in combinations(D,3)):
        return "dominating_triple",None
    P,H = masks(A)
    def witnesses(os):
        return [sum(1<<i for i,m in enumerate(os) if not d&m) for d in D]
    p,h = witnesses(P),witnesses(H)
    if not all(p):
        return "missing_P5",None
    minhole = min((a&b).bit_count() for a,b in combinations(h,2))
    if not minhole:
        return "missing_hole",None
    return "passes_all", (len(P),len(H),min(x.bit_count() for x in p),minhole)

def sphere(n,r,seconds,buckets):
    seed,edges,ei,actions = make(n)
    e = len(edges)
    full = (1<<n)-1
    ranks = [[comb(i,j) if i>=j else 0 for i in range(e)] for j in range(1,r+1)]
    def rank(f):
        if r==3:
            return f[0]+ranks[1][f[1]]+ranks[2][f[2]]
        if r==2:
            return f[0]+ranks[1][f[1]]
        return f[0] if r else 0
    seen = bytearray(comb(e,r))
    count,weighted,games = Counter(),Counter(),Counter()
    best = None
    deadline = monotonic()+seconds
    end = "EXHAUSTED"
    # Positive assumptions on exactly r flips uniquely specify the graph.
    # Learned P6 clauses forbid the same induced path regardless of edits
    # outside its six vertices. No symmetry assumption is passed to SAT.
    cnf = CardEnc.atmost(list(range(1,e+1)),bound=r)
    with Minisat22(bootstrap_with=cnf.clauses) as S:
        for ordinal,F in enumerate(colex(e,r)):
            if seen[ordinal]:
                continue
            if monotonic()>deadline:
                end = "TIMEOUT"
                break
            assert ordinal==rank(F)
            q = [F]
            seen[ordinal] = 1
            for f in q:
                for s in actions:
                    g = tuple(sorted(s[i] for i in f))
                    j = rank(g)
                    if not seen[j]:
                        seen[j] = 1
                        q.append(g)
            weight = len(q)
            if not S.solve(assumptions=[i+1 for i in F]):
                reason = "P6"
            else:
                A = seed[:]
                for i in F:
                    u,v = edges[i]
                    A[u] ^= 1<<v
                    A[v] ^= 1<<u
                bad = next(paths(A,6),None)
                if bad is not None:
                    sign = set(F)
                    ids = [ei[tuple(sorted(ab))] for ab in combinations(bad,2)]
                    S.add_clause([-(i+1) if i in sign else i+1 for i in ids])
                    reason = "P6"
                else:
                    reason,metrics = classify(A)
                    if reason=="passes_all":
                        G = nx.Graph()
                        G.add_nodes_from(range(n))
                        G.add_edges_from((u,v) for u,v in edges if A[u]>>v&1)
                        ds = [a.bit_count() for a in A]
                        key = tuple(sorted((ds[i],tuple(sorted(ds[j] for j in bits(a))))
                                           for i,a in enumerate(A)))
                        bucket = buckets[key]
                        hit = next((rec for rec in bucket if nx.is_isomorphic(G,rec[0])),None)
                        if hit is None:
                            E,h = game(A,3)
                            if np.all(E!=0):
                                print("COUNTEREXAMPLE","n",n,"edit_radius",r,"adjacency",
                                      [list(bits(a)) for a in A],"induced_P6",0,
                                      "rounds",h,"all_openings",len(E),"min_starts",
                                      min(int(x).bit_count() for x in E),
                                      "closed_masks_uint32le_sorted_triples_zlib_b85",
                                      base64.b85encode(zlib.compress(E.astype("<u4").tobytes())).decode(),
                                      flush=True)
                                return True
                            E2,h2 = game(A,2)
                            k = 3 if np.all(E2!=0) else 2
                            hit = (G,k,h,h2)
                            bucket.append(hit)
                            games["new_isomorphism_classes"] += 1
                        _,k,h,h2 = hit
                        games["exactly_three_labelled" if k==3 else "at_most_two_labelled"] += weight
                        score = (k,len(h),h[1] if len(h)>1 else 0)
                        if best is None or score>best[0]:
                            best = (score,[edges[i] for i in F],metrics,h2,h)
            count[reason] += 1
            weighted[reason] += weight
    if end=="EXHAUSTED":
        assert sum(weighted.values())==comb(e,r)==sum(seen)
    print("ORDER",n,"EXACT_EDIT_DISTANCE",r,end,
          "labelled_checked",sum(weighted.values()),"of",comb(e,r),
          "orbit_counts",dict(count),"labelled_counts",dict(weighted),
          "game_results",dict(games),
          "best_(score,flips,(P5,holes,minP5,minH),two_cop_history,three_cop_history)",
          best,flush=True)
    return False

def run():
    end = monotonic()+255
    buckets = {n:defaultdict(list) for n in (19,20,21)}
    for r in range(4):
        for n in (19,20,21):
            remaining = end-monotonic()
            if remaining<=0:
                print("TIMEOUT before order",n,"radius",r,flush=True)
                return
            budget = min(remaining, 24 if r<3 else remaining/(22-n))
            if sphere(n,r,budget,buckets[n]):
                return
    print("distinct_surviving_classes_by_order",
          {n:sum(len(b) for b in bs.values()) for n,bs in buckets.items()})
run()
```
