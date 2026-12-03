```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

V = tuple(range(14))
X, Y = V[:6], V[6:12]
ALL = (1 << 14) - 1
deletions = [sum(1 << i for i in s) for k in range(3) for s in combinations(V,k)]

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def reach(rows, root, alive):
    seen = todo = 1 << root
    while todo:
        t = todo & -todo
        todo ^= t
        new = rows[t.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def run(heads):
    ti,ci = iter(Y),iter(X)
    T = [12 if i==2 else 13 if i==5 else next(ti) for i in range(8)]
    C = [12 if i==heads[0] else 13 if i==heads[1] else next(ci) for i in range(8)]
    H = [(T[(j+1)//2],C[j//2]) for j in range(15)]
    A = [(u,v) for u in V for v in V if u!=v and (u in X or v in Y)]
    index = {e:i for i,e in enumerate(A)}
    assert len(A)==120 and not set(A).intersection(H)
    def table(edges, end):
        one = [sum(1<<j for j,e in enumerate(edges) if e[end]==u) for u in V]
        result = [0]*(ALL+1)
        for m in range(1,ALL+1):
            t = m & -m
            result[m] = result[m^t] | one[t.bit_length()-1]
        return result
    at,ah,ht,hh = [table(E,i) for E in (A,H) for i in (0,1)]

    # No partition SAT variables. Store exactly which optional cells a
    # cut forbids. Include even singleton shores and all sizes of S <= 2.
    demand = set()
    options = [set() for _ in H]
    for s in deletions:
        alive = ALL^s
        L = (alive-1)&alive
        while L:
            R = alive^L
            h = ht[L]&hh[R]
            if not h:
                demand.add(at[L]&ah[R])
            elif h & (h-1)==0:
                options[h.bit_length()-1].add(at[L]&ah[R])
            L = (L-1)&alive
    assert 0 not in demand

    # Plain exact cardinality clauses; all SAT variables are arc cells.
    degree_positive = set()
    negative = []
    def exact(js, d):
        assert 0 <= d <= len(js)
        for q in combinations(js,len(js)-d+1):
            degree_positive.add(sum(1<<i for i in q))
        for q in combinations(js,d+1):
            negative.append([-(i+1) for i in q])
    exact([index[x,y] for x in X for y in Y],1)
    for u in V:
        exact(list(bits(at[1<<u])),(3 if u in X else 4)-sum(i==u for i,j in H))
        exact(list(bits(ah[1<<u])),(3 if u in Y else 4)-sum(j==u for i,j in H))
    pos = degree_positive|demand
    sat = Solver(name='m22',bootstrap_with=negative)
    for p in pos:
        sat.add_clause([i+1 for i in bits(p)])

    def verify():
        model = {l for l in sat.get_model() if l>0}
        E = set(H)|{e for i,e in enumerate(A) if i+1 in model}
        out = [sum(1<<j for i,j in E if i==u) for u in V]
        inc = [sum(1<<i for i,j in E if j==u) for u in V]
        assert [r.bit_count() for r in out]==[3]*6+[4]*8
        assert [r.bit_count() for r in inc]==[4]*6+[3]*6+[4]*2
        for s in deletions:
            alive = ALL^s
            root = next(bits(alive))
            assert reach(out,root,alive)==reach(inc,root,alive)==alive
        return out

    baseline = 0
    for x in X:
        for y in Y:
            if sat.solve(assumptions=[index[x,y]+1]):
                out = verify()
                assert out[x]>>y&1
                baseline += 1
    print("heads",heads,"independently verified strong bridges",baseline,flush=True)

    # Inverted index: cover(p) identifies all potential witnesses whose
    # forbidden cells include every cell of p. A positive clause with
    # support p therefore eliminates every one of them simultaneously.
    masks = sorted(set.union(*options))
    idx = {m:j for j,m in enumerate(masks)}
    n = len(masks)
    raw = np.frombuffer(b''.join(m.to_bytes(15,'little') for m in masks),
                        dtype=np.uint8).reshape(n,15)
    covered = [int.from_bytes(r.tobytes(),'little') for r in
               np.packbits(np.unpackbits(raw,axis=1,bitorder='little').T,
                           axis=1,bitorder='little')]
    def cover(p, live):
        for i in bits(p):
            live &= covered[i]
            if not live:
                break
        return live
    def bitset(indices):
        a = bytearray((n+7)//8)
        for j in indices:
            a[j//8] |= 1<<(j%8)
        return int.from_bytes(a,'little')
    per = [bitset(idx[m] for m in opts) for opts in options]
    def counts(live):
        return [(p&live).bit_count() for p in per]

    live = (1<<n)-1
    print("distinct forbidden masks per heavy arc",counts(live),flush=True)
    for p in sorted(degree_positive,key=int.bit_count):
        live ^= cover(p,live)
    print("after direct degree/bridge clauses",counts(live),flush=True)
    for p in sorted(demand,key=int.bit_count):
        live ^= cover(p,live)
    print("also after direct strength-clause domination",counts(live),flush=True)

    proofs = Counter()
    found = {}
    for e,ps in enumerate(per):
        while ps&live:
            j = next(bits(ps&live))
            banned = masks[j]
            if sat.solve(assumptions=[-(i+1) for i in bits(banned)]):
                out = verify()
                u,v = H[e]
                out[u] ^= 1<<v
                sep = next((tuple(bits(s)) for s in deletions
                            if not s&((1<<u)|(1<<v)) and not (reach(out,u,ALL^s)>>v&1)),None)
                assert sep is not None
                out[u] ^= 1<<v
                found[e]=(sep,out)
                break
            core = sat.get_core()
            assert core and all(l<0 for l in core)
            p = sum(1<<(-l-1) for l in core)
            assert p&banned==p
            elim = cover(p,live)
            assert elim>>j&1
            live ^= elim
            proofs[len(core)] += 1
    print("infeasible-core sizes and counts",dict(sorted(proofs.items())),
          "individually attainable heavy indices",sorted(found),flush=True)
    if found:
        for e,(sep,out) in found.items():
            print("attained",H[e],"separator",sep,"outgoing row masks",out,flush=True)
    sat.delete()

run((0,7))
run((5,2))
```
