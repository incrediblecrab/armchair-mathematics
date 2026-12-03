```python
from collections import Counter
from itertools import combinations, permutations, product
from pysat.solvers import Solver

# A half of a crossed filling may have cut vertices. Test its sufficient
# coloring condition blockwise, regardless of the total order of the half.
# Cone the outer cycle of a 2-connected block to z. Conversely, deleting
# any z from a sphere triangulation gives such a simple-boundary disk.
def links(F):
    n = 1 + max(max(f) for f in F)
    suc = [{} for _ in range(n)]
    for a,b,c in F:
        for v,x,y in ((a,b,c),(b,c,a),(c,a,b)):
            assert x not in suc[v]
            suc[v][x] = y
    R = []
    for S in suc:
        w = min(S)
        r = [w]
        while S[r[-1]] != w:
            r.append(S[r[-1]])
            assert len(r) <= len(S)
        assert len(r) == len(S)
        R.append(tuple(r))
    return R

def canonical(R):
    # A directed edge and an orientation determine the entire rooted map.
    deg = list(map(len,R))
    sig = [(deg[v],tuple(sorted(deg[w] for w in r))) for v,r in enumerate(R)]
    key = min((sig[v],sig[w]) for v,r in enumerate(R) for w in r)
    best = None
    for v,r in enumerate(R):
        for w in r:
            if (sig[v],sig[w]) != key:
                continue
            for d in (1,-1):
                ids = {v:0}
                queue = [(v,w)]
                code = bytearray()
                for h,anchor in queue:
                    ring = R[h]
                    k = ring.index(anchor)
                    code.append(len(ring))
                    for j in range(len(ring)):
                        u = ring[(k+d*j) % len(ring)]
                        if u not in ids:
                            ids[u] = len(ids)
                            queue.append((u,h))
                        code.append(ids[u])
                assert len(ids) == len(R)
                if best is None or code < best:
                    best = bytes(code)
    return best

def enlarge(reps):
    out = {}
    for F,R in reps:
        z = len(R)
        for h,r in enumerate(R):
            keep = [f for f in F if h not in f]
            for i,j in combinations(range(len(r)),2):
                new = keep + [(z if i <= k < j else h, u, r[(k+1)%len(r)])
                              for k,u in enumerate(r)]
                new += [(h,r[i],z),(h,z,r[j])]
                S = links(new)
                out.setdefault(canonical(S),(new,S))
    return list(out.values())

def lit(v,c):
    return 4*v+c+1

def gates(v,n):
    return 4*n+v+1

examples = {}
def test_apex(R,z):
    n = len(R)
    V = sorted(set(range(n))-{z})
    N = {v:set(R[v])-{z} for v in V}
    rim = R[z]
    answer = Counter()
    with Solver(name="g3") as sol:
        for v,U in N.items():
            sol.add_clause([lit(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-lit(v,a),-lit(v,b)])
            for T in combinations(range(4),min(3,len(U))-1):
                sol.add_clause([-gates(v,n)]+[lit(w,c) for w in U for c in range(4)
                                              if c not in T])
        def solve(assume, tested):
            if not sol.solve(assumptions=[gates(v,n) for v in tested]+assume):
                return None
            pos = set(sol.get_model())
            c = {v:next(a for a in range(4) if lit(v,a) in pos) for v in V}
            assert all(len({c[w] for w in N[v]}) >= min(3,len(N[v])) for v in tested)
            return c
        assert solve([],V) is not None or not any(
            all(len({word[V.index(w)] for w in U}) >= min(3,len(U)) for U in N.values())
            for word in product(range(4),repeat=len(V)))
        if solve([],V) is None:
            print("COUNTEREXAMPLE: deleted apex",z,"oriented sphere links",R,flush=True)
            raise SystemExit
        for i,h in enumerate(rim):
            x,y = rim[i-1],rim[(i+1)%len(rim)]
            no_h = [v for v in V if v!=h]
            found = False
            for label,strict,full in (("full/rainbow",True,True),
                                      ("full/both differ",False,True),
                                      ("except root/both differ",False,False)):
                a = [lit(h,0)] + ([lit(x,1),lit(y,2)] if strict
                                  else [-lit(x,0),-lit(y,0)])
                c = solve(a,V if full else no_h)
                if c is not None:
                    assert c[x] != c[h] != c[y] and (not strict or c[x]!=c[y])
                    found = True
                    break
            if not found:
                label = "half condition fails"
            answer[label] += 1
            if label != "full/rainbow" and label not in examples:
                examples[label] = (len(V),z,h,x,y,tuple(R),c)
    return answer

F0 = [(0,1,2),(0,3,1),(0,2,3),(1,3,2)]
reps = [(F0,links(F0))]
total = Counter()
for n,expected in enumerate((1,1,2,5,14,50,233,1249),4):
    if n > 4:
        reps = enlarge(reps)
    assert len(reps) == expected
    tally = Counter()
    for F,R in reps:
        for z in range(n):
            tally.update(test_apex(R,z))
    assert sum(tally.values()) == expected*(6*n-12)
    total.update(tally)
    print("block order, sphere maps, ordered (apex,root) cases by strongest witness:",
          n-1,expected,sorted(tally.items()),flush=True)
print("totals:",sorted(total.items()),"first exceptions:",examples)

# Join fully satisfied blocks away from the designated root. A bridge is
# colored properly. Fix the articulation color 0; permute the second block
# to satisfy the joined star. Degrees >=3 are represented by 3.
P = [(0,*p) for p in permutations((1,2,3))]
def masks(d):
    return [s for s in range(1,16) if min(3,s.bit_count()) == d
            and not (d == 1 and s == 1)]
hist = Counter()
for d,e in product((1,2,3),repeat=2):
    for A,B in product(masks(d),masks(e)):
        k = sum((A | sum(1<<p[j] for j in range(4) if B>>j&1)).bit_count()
                >= min(3,d+e) for p in P)
        assert k
        hist[k] += 1
print("articulation profiles by number of successful permutations:",sorted(hist.items()))
```
