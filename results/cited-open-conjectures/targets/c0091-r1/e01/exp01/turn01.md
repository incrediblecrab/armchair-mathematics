```python
from pathlib import Path
from tempfile import NamedTemporaryFile

src = r'''
from itertools import combinations, permutations, product, groupby
from math import factorial, prod
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def orientations(k):
    transforms = [[sum((((m >> ((d*i+t) % 5)) & 1) ^ (d == -1)) << i
                       for i in range(5)) for m in range(32)]
                  for t in range(5) for d in (1,-1)]
    def rec(rows, i):
        if i == 5:
            a = tuple(sorted(rows))
            orbit = {tuple(sorted(T[m] for m in a)) for T in transforms}
            if a == min(orbit):
                yield a, len(orbit)*factorial(k)//prod(factorial(n) for n in Counter(a).values())
            return
        groups = [(m,len(list(g))) for m,g in groupby(rows)]
        for ns in product(*(range(n+1) for _,n in groups)):
            if sum(ns) != k//2:
                continue
            b = []
            for (m,n),s in zip(groups,ns):
                b += [m]*(n-s) + [m+(1<<i)]*s
            yield from rec(b,i+1)
    return list(rec([0]*k,0))

def run(k, limit=290):
    start = monotonic()
    n = 5*k
    L = [v//5*5+(v%5-1)%5 for v in range(n)]
    R = [v//5*5+(v%5+1)%5 for v in range(n)]
    def X(v,j): return 4*v+j+1
    def A(v,j): return 4*n+X(v,j)
    def edge(u,v): return (min(u,v),max(u,v))
    E = [edge(5*r+i,5*s+(i+1)%5) for i in range(5)
         for r in range(k) for s in range(k) if r != s]
    ev = {e:8*n+h+1 for h,e in enumerate(E)}
    assert len(ev) == len(E)
    oracle = Solver(name='g4')
    oc = oracle.add_clause
    for v in range(n):
        oc([X(v,j) for j in range(4)])
        for j,h in combinations(range(4),2):
            oc([-X(v,j),-X(v,h)])
        for j in range(4):
            oc([-X(v,j),-X(R[v],j)])
            oc([-A(v,j),-X(v,j)])
            oc([-A(v,j),-X(L[v],j),-X(R[v],j)])
            for h in range(4):
                if h != j:
                    oc([-A(v,j),-X(L[v],h),X(R[v],h),X(R[v],j)])
    for (u,v),z in ev.items():
        for j in range(4):
            oc([-z,-X(u,j),A(v,j)])
            oc([-z,-X(v,j),A(u,j)])
    oc([X(0,0)])
    oc([X(1,1)])
    for v in range(2,n):
        oc([-X(v,3)]+[X(w,2) for w in range(2,v)])
    def colour(edges):
        if not oracle.solve(assumptions=[ev[e] for e in sorted(edges)]):
            return None
        pos = set(oracle.get_model())
        c = [next(j for j in range(4) if X(v,j) in pos) for v in range(n)]
        assert all(c[v] != c[R[v]] for v in range(n))
        assert all(good(c,e) for e in edges)
        return c
    def good(c,e):
        u,v = e
        return (c[u] != c[v] and len({c[L[u]],c[R[u]],c[v]}) == 2
                and len({c[L[v]],c[R[v]],c[u]}) == 2)
    patterns = orientations(k)
    pats = len(patterns)
    assert sum(w for a,w in patterns) == len(list(combinations(range(k),k//2)))**5
    totals = Counter()
    print('k',k,'orientation orbits',pats,flush=True)
    for idx,(rows,weight) in enumerate(patterns):
        opts = []
        for i in range(5):
            f = [r for r in range(k) if rows[r] >> i & 1]
            b = [r for r in range(k) if not (rows[r] >> ((i+1)%5) & 1)]
            opts.append([tuple(edge(5*r+i,5*s+(i+1)%5) for r,s in zip(f,p))
                         for p in permutations(b) if all(r != s for r,s in zip(f,p))])
        lens = list(map(len,opts))
        size = prod(lens)
        if not size:
            totals['patterns_done'] += 1
            continue
        universe = (1<<size)-1
        gen = Solver(name='g3')
        masks, ids = [], []
        z = 0
        for i,h in enumerate(lens):
            stride = prod(lens[:i])
            periodic = universe//((1<<(stride*h))-1)*((1<<stride)-1)
            masks.append([periodic<<(j*stride) for j in range(h)])
            ids.append(list(range(z+1,z+h+1)))
            z += h
            gen.add_clause(ids[-1])
            for x,y in combinations(ids[-1],2):
                gen.add_clause([-x,-y])
        live = universe
        for S in range(1,(1<<k)-1,2):
            clause, crossed = [], 0
            for i,oo in enumerate(opts):
                for j,o in enumerate(oo):
                    if any(((S>>(u//5))^(S>>(v//5))) & 1 for u,v in o):
                        clause.append(ids[i][j])
                        crossed |= masks[i][j]
            gen.add_clause(clause)
            live &= crossed
        connected = live.bit_count()
        totals['labelled_matchings_seen'] += weight*size
        totals['labelled_connected_seen'] += weight*connected
        unions = [set(e for o in oo for e in o) for oo in opts]
        first = True
        while gen.solve():
            if monotonic()-start >= limit:
                print('TIME LIMIT',idx,'of',pats,dict(totals),flush=True)
                gen.delete(); oracle.delete()
                return
            pos = set(gen.get_model())
            js = [next(j for j,x in enumerate(ii) if x in pos) for ii in ids]
            number = sum(j*prod(lens[:i]) for i,j in enumerate(js))
            assert (live >> number) & 1
            M = set(e for i,j in enumerate(js) for e in opts[i][j])
            assert len(M)*2 == n and len({v for e in M for v in e}) == n
            assert all(good([v%5 for v in range(n)], e) for e in M)
            c = colour(set.union(*unions)) if first else None
            first = False
            if c is None:
                c = colour(M)
                if c is None:
                    print('CANDIDATE',k,'matching',sorted(M),'rows',rows,
                          'prior coverage',dict(totals),flush=True)
                    gen.delete(); oracle.delete()
                    return
                required = set(M)
                for es in sorted(unions,key=len,reverse=True):
                    if all(good(c,e) for e in es):
                        required.update(es)
                    else:
                        other = colour(required|es)
                        if other is not None:
                            c = other
                            required.update(es)
            bad, badmask = [], 0
            for i,oo in enumerate(opts):
                for j,o in enumerate(oo):
                    if not all(good(c,e) for e in o):
                        bad.append(ids[i][j])
                        badmask |= masks[i][j]
            new = live & badmask
            assert new != live and not ((new >> number) & 1)
            totals['labelled_connected_certified'] += weight*(live.bit_count()-new.bit_count())
            totals['four_colour_certificates'] += 1
            live = new
            gen.add_clause(bad)
        assert not live
        gen.delete()
        totals['patterns_done'] += 1
        if k >= 6 and (idx+1)%150 == 0:
            print('progress',idx+1,dict(totals),'seconds',round(monotonic()-start,1),flush=True)
    oracle.delete()
    assert totals['labelled_connected_certified'] == totals['labelled_connected_seen']
    print('EXHAUSTED',k,dict(totals),'seconds',round(monotonic()-start,2),flush=True)
'''
with NamedTemporaryFile(mode="w", prefix="pentagon_cegis_", suffix=".py", delete=False) as f:
    f.write(src)
    print("Runner for next turn:", f.name, flush=True)
exec(compile(src, "<pentagon-cegis>", "exec"))
run(4)
```
