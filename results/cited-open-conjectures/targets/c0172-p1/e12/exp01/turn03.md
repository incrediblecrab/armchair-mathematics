```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Allow an independent guard in EVERY triangular face on BOTH sides,
# including the faces created by either way of filling each quadrilateral.
cells = ((0,1,2,6),(2,3,7),(3,4,5,7),(5,6,7),
         (2,6,7),(5,6,9),(5,9,10),(0,6,11))
path = {(i,i+1) for i in range(5)}
def half(modes):
    fs = []
    for i,f in enumerate(cells):
        if len(f) == 3:
            fs.append(f)
        else:
            mode = modes[i != 0]
            if mode == 'C':
                fs.extend((a,b,12 if i == 0 else 14)
                          for a,b in zip(f,f[1:]+f[:1]))
            else:
                k = int(mode)
                a,b,c,d = f[k:]+f[:k]
                fs.extend(((a,b,c),(a,c,d)))
    return tuple(fs)

def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

def check_disk(fs):
    inc = Counter(tuple(sorted(e)) for f in fs for e in combinations(f,2))
    assert len(set(map(frozenset,fs))) == len(fs)
    assert all(len(set(f)) == 3 for f in fs) and set(inc.values()) <= {1,2}
    g = nx.Graph(list(inc))
    rim = nx.Graph([e for e,h in inc.items() if h == 1])
    assert nx.is_connected(g) and nx.is_connected(rim)
    assert all(d == 2 for _,d in rim.degree()) and len(g)-len(inc)+len(fs) == 1
    for v in g:
        link = nx.Graph([tuple(x for x in f if x != v) for f in fs if v in f])
        deg = sorted(d for _,d in link.degree())
        assert nx.is_connected(link)
        assert deg == ([1,1]+[2]*(len(link)-2) if v in rim else [2]*len(link))
    return nx.cycle_basis(rim)[0]

def realize(fs,mask):
    base = 1+max(max(f) for f in fs)
    return tuple(t for j,f in enumerate(fs) for t in
                 ([(a,b,base+j) for a,b in combinations(f,2)] if mask>>j&1 else [f]))

def exact_zero_check(fs):
    outer = check_disk(fs)
    g = nx.Graph(list(edges(fs)))
    def X(v,c):
        return 1+4*v+c
    with Solver(name='g3') as sol:
        for v in g:
            sol.add_clause([X(v,c) for c in range(4)])
            for c,d in combinations(range(4),2):
                sol.add_clause([-X(v,c),-X(v,d)])
            for cols in combinations(range(4),min(3,len(g[v]))-1):
                sol.add_clause([X(u,c) for u in g[v] for c in range(4) if c not in cols])
        assert not sol.solve()
    print("ZERO unrestricted maps. Outer:",outer,"bounded triangles:",fs,flush=True)

def cover(fs):
    g = nx.Graph(list(edges(fs)))
    V = sorted(g)
    n,t = len(V),len(fs)
    vid = {v:i for i,v in enumerate(V)}
    def X(v,c):
        return 1+4*vid[v]+c
    R = [4*n+1+i for i in range(t)]
    S = [4*n+t+1+i for i in range(n)]
    P = 4*n+t+n+1
    inc = [[i for i,f in enumerate(fs) if v in f] for v in V]
    with Solver(name='g4') as ext, Solver(name='g3') as marks:
        for h,v in enumerate(V):
            ext.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                ext.add_clause([-X(v,a),-X(v,b)])
            for cols in combinations(range(4),min(3,len(g[v]))-1):
                ext.add_clause([-S[h]]+[X(u,c) for u in g[v]
                                        for c in range(4) if c not in cols])
            # Marker variable t+1+h means NO selected face meets v.
            y = t+1+h
            marks.add_clause([y]+[1+i for i in inc[h]])
            for i in inc[h]:
                marks.add_clause([-y,-1-i])
        for i,f in enumerate(fs):
            for a,b in combinations(f,2):
                for c in range(4):
                    ext.add_clause([-R[i],-X(a,c),-X(b,c)])
        for a,b in sorted(path):
            for c in range(4):
                ext.add_clause([-P,-X(a,c),-X(b,c)])

        def read():
            model = set(ext.get_model())
            z = {v:next(c for c in range(4) if X(v,c) in model) for v in V}
            good = {R[i] for i,f in enumerate(fs) if len({z[v] for v in f}) == 3}
            good.update(S[h] for h,v in enumerate(V)
                        if len({z[u] for u in g[v]}) >= min(3,len(g[v])))
            return z,good

        nw = improper = 0
        first_improper = None
        while marks.solve():
            model = set(marks.get_model())
            selected = {i for i in range(t) if i+1 in model}
            mask = sum(1<<i for i in selected)
            must = [R[i] for i in sorted(selected)]
            must += [S[h] for h in range(n) if selected.isdisjoint(inc[h])]
            # P is only a preference. Always retry unrestricted before
            # declaring a failure; the four colors need not be proper.
            extra = [P]
            if not ext.solve(assumptions=must+extra):
                extra = []
                if not ext.solve(assumptions=must):
                    print("Candidate guard mask:",mask,flush=True)
                    exact_zero_check(realize(fs,mask))
                    raise SystemExit
                improper += 1
                if first_improper is None:
                    first_improper = mask
            z,good = read()
            assert set(must) <= good
            for k in R+S:
                if k not in good and ext.solve(assumptions=sorted(good)+extra+[k]):
                    z,new = read()
                    assert good < new and k in new
                    good = new

            # This single bare map certifies every specification M with
            # M contained in its rainbow faces and touching every deficient
            # bare vertex. Give each selected guard its face's missing color.
            # Conversely an untouched star is unchanged and a guard must
            # see a rainbow triangle, so the extension test is exact.
            nonrain = [i+1 for i in range(t) if R[i] not in good]
            untouched = [t+1+h for h in range(n) if S[h] not in good]
            assert not (set(nonrain+untouched) & model)
            marks.add_clause(nonrain+untouched)
            nw += 1

            # Verify the witness directly on the selected glued graph.
            actual = realize(fs,mask)
            first = 1+max(V)
            for i in selected:
                z[first+i], = set(range(4))-{z[v] for v in fs[i]}
            gg = nx.Graph(list(edges(actual)))
            assert all(len({z[u] for u in gg[v]}) >= min(3,len(gg[v])) for v in gg)
        return nw,improper,first_improper

modes = list(product('C01',repeat=2))
catalog = [half(x) for x in modes]
for f in catalog:
    rim = check_disk(f)
    assert path <= {tuple(sorted(e)) for e in zip(rim,rim[1:]+rim[:1])}
tot = Counter()
by_size = Counter()
hard = None
start = monotonic()
for i,a in enumerate(catalog):
    for j in range(i,len(catalog)):
        for rev in (0,1):
            def rel(v):
                return (5-v if rev else v) if v<6 else v+32
            b = tuple(tuple(map(rel,f)) for f in catalog[j])
            if edges(a) & edges(b) != path:
                tot['duplicate_chord'] += 1
                continue
            fs = a+b
            check_disk(fs)
            nw,ni,mi = cover(fs)
            tot['admissible_core_gluings'] += 1
            tot['certified_guard_specifications'] += 1<<len(fs)
            tot['cover_witnesses'] += nw
            tot['representatives_requiring_improper_path'] += ni
            tot['cores_with_one_universal_witness'] += (nw == 1)
            by_size[len(fs)] += 1
            if hard is None or nw>hard[0]:
                hard = (nw,modes[i],modes[j],rev,ni,mi,len(fs))
            if mi is not None:
                print("Forced improper path:",modes[i],modes[j],rev,"mask",mi,flush=True)
    print("Completed first-half mode",modes[i],"totals",dict(tot),
          "elapsed",round(monotonic()-start,1),flush=True)
print("Core counts by number of independently guardable faces:",sorted(by_size.items()))
print("Largest witness cover (not necessarily minimum):",hard)
```
