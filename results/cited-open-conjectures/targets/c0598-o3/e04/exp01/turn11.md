```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from time import monotonic
import base64, zlib
import numpy as np
import networkx as nx
from pysat.solvers import Minisat22

# A bounded-order SAT slice with one completely unrestricted vertex x.
# Leave out zero, one, or two twins from the doubled Petersen graph.
# Unlike a twin-only search, x can distinguish every pair of old twins.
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
        for v in bits(avail&A[u]):
            yield from ext(p+(v,),avail&~A[u]&~(1<<v))
    for u in range(len(A)):
        yield from ext((u,),full^(1<<u))

def mask(p):
    return sum(1<<u for u in p)

def holes(A):
    out = set()
    for k in (4,5,6):
        for p in paths(A,k-1):
            m = mask(p)
            t = A[p[0]] & A[p[-1]] & ~m
            for u in p[1:-1]:
                t &= ~A[u]
            out.update(m|(1<<u) for u in bits(t))
    return sorted(out)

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
    ix = tuple(np.asarray(z) for z in zip(*combinations_with_replacement(range(n),k)))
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

pairs5 = list(combinations(range(5),2))
P = [sum(1<<j for j,b in enumerate(pairs5) if not set(a)&set(b)) for a in pairs5]
group = [tuple(pairs5.index(tuple(sorted((s[a],s[b])))) for a,b in pairs5)
         for s in permutations(range(5))]
assert len(set(group))==120
limit = monotonic()+255

def search(single,reps):
    bags = [[i] for i in range(10)]
    old = 10
    for i in range(10):
        if i not in single:
            bags[i].append(old)
            old += 1
    proj = [0]*old
    for i,bag in enumerate(bags):
        for u in bag:
            proj[u] = i
    A = [sum(1<<v for v,j in enumerate(proj) if P[i]>>j&1) for i in proj]
    D = [a|(1<<u) for u,a in enumerate(A)]
    full = (1<<old)-1
    olds = range(old)
    assert next(paths(A,6),None) is None
    H = holes(A)
    PP = {mask(p) for p in paths(A,5)}
    pin = next((p,u) for p in paths(A,5) for u in olds if not mask(p)&D[u])
    assert all(any(not d&p for p in PP) for d in D)
    stabilizer = [s for s in group if {s[i] for i in single}==set(single)]
    stats = Counter()
    spectrum = Counter()
    histories = Counter()
    best = None
    checked = set()
    with Minisat22() as sat:
        top = old
        def lit(u):
            return u+1
        def witness(pos,neg):
            nonlocal top
            assert not pos&neg
            top += 1
            q = top
            for u in bits(pos):
                sat.add_clause([-q,lit(u)])
            for u in bits(neg):
                sat.add_clause([-q,-lit(u)])
            return q
        sat.add_clause([lit(u) for u in olds])  # x must be connected
        for bag in bags:
            if len(bag)==2:
                sat.add_clause([-lit(bag[1]),lit(bag[0])])
        for u,v in combinations(olds,2):
            # A triple {x,u,v} cannot dominate.
            sat.add_clause([-lit(w) for w in bits(full&~(D[u]|D[v]))])
        for u,v,w in combinations(olds,3):
            if (D[u]|D[v]|D[w])==full:
                for a in (u,v,w):
                    sat.add_clause([-lit(a)])

        # Witnesses for different guards are shared, never made disjoint.
        holevars = {h:witness(0,h) for h in H}
        for u in olds:
            sat.add_clause([q for h,q in holevars.items() if not h&D[u]])
        sat.add_clause([witness(0,p) for p in PP])
        deficits = [(u,v) for u,v in combinations(olds,2)
                    if not any(not h&(D[u]|D[v]) for h in H)]
        pv = {}
        for u,v in deficits:
            sat.add_clause([-lit(u)])
            sat.add_clause([-lit(v)])
            residue = full&~(D[u]|D[v])
            choices = []
            for k in (3,4,5):
                for p in paths(A,k):
                    m = mask(p)
                    if m&~residue:
                        continue
                    ends = (1<<p[0])|(1<<p[-1])
                    key = (ends,m^ends)
                    if key not in pv:
                        pv[key] = witness(*key)
                    choices.append(pv[key])
            sat.add_clause(choices)
        exhausted = False
        while monotonic()<limit:
            sat.conf_budget(3000)
            result = sat.solve_limited()
            if result is None:
                continue
            if not result:
                exhausted = True
                break
            model = sat.get_model()
            t = sum(1<<u for u in olds if model[u]>0)
            G = [a|(((t>>u)&1)<<old) for u,a in enumerate(A)]+[t]
            bad = list(paths(G,6))
            stats["SAT_models"] += 1
            if bad:
                cuts = set()
                for p in bad:
                    assert old in p
                    sub = mask(p)^(1<<old)
                    cuts.add((sub,t&sub))
                for sub,sgn in cuts:
                    sat.add_clause([-lit(u) if sgn>>u&1 else lit(u) for u in bits(sub)])
                stats["P6_trace_cuts"] += len(cuts)
                continue

            counts = tuple(sum((t>>u)&1 for u in bag) for bag in bags)
            orb = set()
            lab = 0
            for s in stabilizer:
                digits = [0]*10
                for i in range(10):
                    digits[s[i]] = counts[i]
                z = sum(1<<u for i,bag in enumerate(bags) for u in bag[:digits[i]])
                if z not in orb:
                    lab += 1<<sum(len(bag)==2 and digits[i]==1 for i,bag in enumerate(bags))
                    orb.add(z)
            assert t in orb and not checked&orb
            checked.update(orb)
            for z in orb:
                sat.add_clause([-lit(u) if z>>u&1 else lit(u) for u in olds])
            stats["labelled_surviving_traces"] += lab
            stats["anchor_trace_orbits"] += 1

            # Validate the SAT filters independently on the realized graph.
            GD = [a|(1<<i) for i,a in enumerate(G)]
            gf = (1<<len(G))-1
            GH = holes(G)
            GP = {mask(p) for p in paths(G,5)}
            mins = min(sum(not (p&d) for p in GP) for d in GD)
            minp = min(sum(not (h&(a|b)) for h in GH) for a,b in combinations(GD,2))
            assert mins and minp and all((a|b|c)!=gf for a,b,c in combinations(GD,3))
            graph = nx.Graph()
            graph.add_nodes_from(range(len(G)))
            graph.add_edges_from((u,v) for u,a in enumerate(G) for v in bits(a) if v>u)
            bucket = reps[tuple(sorted(d for _,d in graph.degree()))]
            if any(nx.is_isomorphic(graph,F) for F in bucket):
                stats["duplicate_unrooted_classes"] += 1
                continue
            bucket.append(graph)
            E,h = game(G,3)
            if np.all(E!=0):
                print("COUNTEREXAMPLE","n",len(G),"adjacency",[list(bits(a)) for a in G],
                      "induced_P6",len(bad),"states",h,"all_openings",len(E),
                      "min_starts",min(int(m).bit_count() for m in E),
                      "closed_masks_uint32le_sorted_triples_zlib_b85",
                      base64.b85encode(zlib.compress(E.astype("<u4").tobytes())).decode(),flush=True)
                return True
            E2,h2 = game(G,2)
            won2 = bool(np.any(E2==0))
            spectrum["at_most_two" if won2 else "exactly_three"] += 1
            histories[len(h)-1] += 1
            score = (not won2,len(h),h[1] if len(h)>1 else 0)
            if best is None or score>best[0]:
                best = (score,t,len(GP),Counter(hh.bit_count() for hh in GH),mins,minp,
                        h2,int(np.count_nonzero(E2)),h,int(np.count_nonzero(E)))
    print("ORDER",old+1,"singleton_Petersen_centers",single,
          "EXHAUSTED_ONE_FREE_VERTEX" if exhausted else "TIMEOUT",
          "pinned_P5_avoider",pin,"deficient_old_pairs",len(deficits),
          "search",dict(stats),"new_nonisomorphic_game_results",dict(spectrum),
          "3cop_rounds",dict(histories),"strongest_(score,trace,P5,holes,minP5,minH,"
          "two_history,covered2,three_history,covered3)",best,flush=True)
    return False

# Under S5 the two singleton centers either meet or are disjoint.
for singleton_cases in [[(0,1),(0,7)],[(0,)], [()]]:
    representatives = defaultdict(list)
    if any(search(s,representatives) for s in singleton_cases):
        break
    if monotonic()>=limit:
        break
```
