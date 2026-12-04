```python
import itertools
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3

# Can the SAME spoke transition be guaranteed at every position, even
# when the 28 bounded faces of H-7 are marked independently?
# Hub=0, left=1, right=2. Incoming promise: left already sees {0,1}
# or is satisfied. Outgoing promise: right sees {0,2} or is satisfied.
# Permuting 1,2,3 then gives all six transitions between distinct spokes.
H = nx.from_graph6_bytes(b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G")
planar, emb = nx.check_planarity(H)
assert planar
rim = tuple(emb.neighbors_cw_order(7))
faces = sorted({tuple(sorted(emb.traverse_face(u,v))) for u,v in emb.edges()
                if 7 not in emb.traverse_face(u,v)})
H.remove_node(7)
assert len(faces) == 28 and all(len(f)==3 for f in faces)

def test(name, g, fs, rim):
    vertices = sorted(g)
    vm = sum(1<<v for v in vertices)
    fm = [sum(1<<v for v in f) for f in fs]
    touched = {0}
    for f in fm:
        touched |= {m|f for m in touched}
    untouched = sorted(vm^m for m in touched)
    # For fixed U the maximal marking is all faces avoiding U. A witness
    # for it works for every marking giving the same U: every touched
    # vertex still sees three colors using just ONE surviving center.
    n = len(untouched)
    full = (1<<n)-1
    def bitset(pred):
        b = bytearray((n+7)//8)
        for i,u in enumerate(untouched):
            if pred(u): b[i//8] |= 1<<(i%8)
        return int.from_bytes(b,"little")
    actv = {v:bitset(lambda u: u>>v&1) for v in vertices}
    actf = [bitset(lambda u:not u&f) for f in fm]
    print(name,"bounded faces, markings, realizable U:",
          len(fs),1<<len(fs),n,flush=True)
    colors = range(4)
    def lit(v,c): return 1+4*v+c
    base = 1+max(lit(v,3) for v in vertices)
    fv = [base+i for i in range(len(fs))]
    vv = {v:base+len(fs)+j for j,v in enumerate(vertices)}
    active = dict(zip(fv,actf))
    active.update({vv[v]:actv[v] for v in vertices})
    common = []
    for v in vertices:
        common.append([lit(v,c) for c in colors])
        common.extend([-lit(v,a),-lit(v,b)] for a,b in itertools.combinations(colors,2))
    for sw,f in zip(fv,fs):
        common.extend([-sw,-lit(v,c),-lit(w,c)]
                      for v,w in itertools.combinations(f,2) for c in colors)
    results = []
    for i,h in enumerate(rim):
        for flip in (0,1):
            l,r = rim[i-1],rim[(i+1)%len(rim)]
            if flip: l,r=r,l
            clauses = [[lit(h,0)],[lit(l,1)],[lit(r,2)]]
            forbidden = {}
            for v in vertices:
                if v==h: masks=[]
                elif v==l: masks=[3]  # must see some color outside {0,1}
                elif v==r: masks=[3,9,10]  # cannot see <=2 colors all avoiding 2
                else:
                    masks=[sum(1<<c for c in p) for p in
                           itertools.combinations(colors,min(3,g.degree(v))-1)]
                forbidden[v]=masks
                for m in masks:
                    clauses.append([-vv[v]]+[lit(w,c) for w in g[v] for c in colors
                                             if not (m>>c)&1])
            remaining = full
            rejected = sat_calls = unsat_calls = 0
            first_bad = None
            with Glucose3(bootstrap_with=common+clauses) as solver:
                while remaining:
                    bit = remaining & -remaining
                    j = bit.bit_length()-1
                    U = untouched[j]
                    assumptions = [s for s,f in zip(fv,fm) if not U&f]
                    assumptions += [vv[v] for v in vertices if U>>v&1 and forbidden[v]]
                    if solver.solve(assumptions=assumptions):
                        sat_calls += 1
                        model = set(solver.get_model())
                        c = {v:next(a for a in colors if lit(v,a) in model) for v in vertices}
                        assert (c[h],c[l],c[r])==(0,1,2)
                        covered = remaining
                        for f,active_face in zip(fs,actf):
                            if len({c[v] for v in f})<3:
                                covered &= ~active_face
                        for v in vertices:
                            seen = sum(1<<a for a in {c[w] for w in g[v]})
                            if any(not (seen & ~m) for m in forbidden[v]):
                                covered &= ~actv[v]
                    else:
                        unsat_calls += 1
                        if first_bad is None: first_bad=tuple(v for v in vertices if U>>v&1)
                        covered = remaining
                        for s in solver.get_core() or []:
                            covered &= active[s]
                        rejected += covered.bit_count()
                    assert covered & bit
                    remaining &= ~covered
            results.append((h,l,r,rejected,sat_calls,unsat_calls,first_bad))
    print(name,"(hub,left,right,failed U,witness maps,unsat cores,first failed U):",
          results,flush=True)
    return sum(row[3] for row in results)

results = []
for name,fs in [
    ('HP',[(0,1,2),(0,2,3)]),
    ('LR',[(0,1,3),(1,2,3)]),
    ('W',[(0,1,4),(1,2,4),(2,3,4),(3,0,4)])]:
    g = nx.Graph()
    for f in fs: g.add_edges_from(itertools.combinations(f,2))
    results.append(test(name,g,fs,(0,1,2,3)))
results.append(test("H-7",H,faces,rim))
print("total failed (sector,orientation,U) transitions:",sum(results))
if not any(results):
    print("All mixtures, reflections and single-stellation subsets work for every k>=3:"
          " use spoke words 123 or 1213 and insert 21 after the initial 1 any number of times.")
```
