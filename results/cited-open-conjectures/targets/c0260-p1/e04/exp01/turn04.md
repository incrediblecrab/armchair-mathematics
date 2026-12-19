```python
from collections import Counter
from itertools import combinations, permutations, product
import base64, json, time, zlib
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

states = sorted({(q,sum(1 << (c-2) for c in uv if c >= 2))
                 for q in range(6) for uv in combinations(set(range(6))-{q},2)})
D = len(states)
si = {s:i for i,s in enumerate(states)}
ren = []
for w,s in product(permutations(range(2)),permutations(range(2,6))):
    p = w+s
    ren.append([si[p[q],sum(1 << (p[c]-2) for c in range(2,6) if m>>(c-2)&1)]
                for q,m in states])
orb = np.full((D,D,D),-1,dtype=np.int16)
reps = []
for a,b,c in product(range(D),repeat=3):
    if orb[a,b,c]<0:
        for p in ren:
            orb[p[a],p[b],p[c]] = len(reps)
        reps.append((a,b,c))
data = b"c-muNfPn@$i;3X?I|CM=z%T(wuz<({H3p^zE~q{hAd$(y(5TTOz|z3*K$*o3B<?<$q2`}F+~@)Z2PTFF9|lJzh6nWm91Lm>EKC9nmmLZiWVSRh^F*v{Q2lClRsI9QW=0PN7c8#e0Ad3;PXLHz7z7v{fZ`xhhG7n)!w#+nb{RefT!0Dcqz0H>EHD`d5Y_?`Gx&kT5+;~9(8oKt9Dw8x`4=n&tPD&R3`~qN2h!{q{{3ghw4ebJT2RM=?fVB3wg(aqKqdqI<;TDv0@T`Y9%LoZ0RW<kD}D"
U = np.unpackbits(np.frombuffer(zlib.decompress(base64.b85decode(data)),np.uint8),
                  bitorder="little")[orb].astype(bool)
assert U.sum()==16344 and all(np.array_equal(U,U.transpose(p)) for p in permutations(range(3)))
assert U[si[0,3],si[0,12],si[0,5]] and U[si[0,3],si[0,12],si[0,10]]
print("Fully replaced hosts: the same pattern of caps works on any spanning 2-factor plus matching.",
      "Give outgoing cycle halves 3, incoming halves 12, and matching halves 5 and 10; all joins color 0.")

def subset_orbits(g):
    autos = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    unseen = set(range(1<<len(g)))
    orbits = []
    while unseen:
        m = min(unseen)
        images = {sum(1<<p[v] for v in g if (m>>v)&1) for p in autos}
        assert images <= unseen
        unseen -= images
        orbits.append((m,len(images)))
    return sorted(orbits,key=lambda t:(t[0].bit_count(),t[0]))

def solve_subsets(g):
    nb = {v:sorted(g[v]) for v in g}
    halves = [(v,w) for v in sorted(g) for w in nb[v]]
    loc = {h:i for i,h in enumerate(halves)}
    def lits(v,w):
        k = loc[v,w]*D
        return list(range(k+1,k+D+1))
    flag = [len(halves)*D+1+v for v in sorted(g)]
    clauses = []
    for v,w in halves:
        L,R = lits(v,w),lits(w,v)
        clauses.append(L)
        clauses.extend([-a,-b] for a,b in combinations(L,2))
        for a,(q,m) in enumerate(states):
            clauses.append([-L[a]]+[R[b] for b,(p,n) in enumerate(states) if p==q and not(m&n)])
    for v in sorted(g):
        A,B,C = (lits(v,w) for w in nb[v])
        # A fragment can realize any U-triple with actual masks contained in its caps.
        for i,j in product(range(D),repeat=2):
            s = U[i,j]
            if not s.all():
                clauses.append([-flag[v],-A[i],-B[j]]+[C[k] for k in np.flatnonzero(s)])
        # At a bare vertex, its three joins must differ; each half-edge cap must
        # contain every strong color on either of the other two joins.
        for L,R in permutations((A,B,C),2):
            for i,(q,m) in enumerate(states):
                clauses.append([flag[v],-L[i]]+[R[j] for j,(p,_) in enumerate(states)
                                                 if p!=q and (p<2 or (m>>(p-2)&1))])
    done, unproved, unknown = {}, [], []
    actual = Counter()
    used = Counter()
    start = time.monotonic()
    with Minisat22(bootstrap_with=clauses) as sat:
        for mask,mult in subset_orbits(g):
            ass = [f if mask>>v&1 else -f for v,f in enumerate(flag)]
            sat.conf_budget(180000)
            ok = sat.solve_limited(assumptions=ass)
            if ok is None:
                unknown.append((mask,mult))
                continue
            if not ok:
                unproved.append((mask,mult))
                continue
            model = {x for x in sat.get_model() if x>0}
            choice = {h:next(i for i,t in enumerate(lits(*h)) if t in model) for h in halves}
            for v,w in halves:
                q,m = states[choice[v,w]]
                p,n = states[choice[w,v]]
                assert q==p and not(m&n)
            for v in sorted(g):
                t = tuple(choice[v,w] for w in nb[v])
                if mask>>v&1:
                    assert U[t]
                    used[min(int(orb[tuple(t[k] for k in p)]) for p in permutations(range(3)))] += 1
                else:
                    cols = [states[i][0] for i in t]
                    assert len(set(cols))==3
                    for j,i in enumerate(t):
                        needed = sum(1<<(c-2) for k,c in enumerate(cols) if j!=k and c>=2)
                        assert needed & ~states[i][1] == 0
            done[mask] = [choice[h] for h in halves]
            actual[mask.bit_count()] += mult
    print("subset representatives SAT / common caps UNSAT / budget:",len(done),unproved,unknown)
    print("labeled placements certified by number replaced:",sorted(actual.items()),
          "time:",round(time.monotonic()-start,2))
    print("distinct commonness checks needed up to port and color permutations:",len(used))
    return done,used

all_done = {}
used_total = Counter()
for name,g in (("K4",nx.complete_graph(4)),("Petersen",nx.petersen_graph())):
    print(name,flush=True)
    done,used = solve_subsets(g)
    all_done[name] = done
    used_total.update(used)
print("Local cap templates actually used, representatives as (pendant color,strong-mask) triples:")
for i in sorted(used_total):
    print(i,[states[k] for k in reps[i]],used_total[i])
raw = json.dumps(all_done,separators=(",",":")).encode()
print("Portable placement certificates (subset mask -> half-edge state IDs; halves lexicographic):")
print(base64.b85encode(zlib.compress(raw,9)).decode())
```
