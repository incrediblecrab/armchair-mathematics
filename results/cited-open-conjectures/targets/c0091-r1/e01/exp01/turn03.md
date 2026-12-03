```python
from collections import Counter
from itertools import combinations, groupby, permutations, product
from math import comb, factorial, prod
from time import monotonic
from pysat.solvers import Solver

def run(k, limit=292):
    start = monotonic()
    n = 5*k
    trans = [[sum((((m >> ((d*i+t) % 5)) & 1) ^ (d == -1)) << i
                  for i in range(5)) for m in range(32)]
             for t in range(5) for d in (1, -1)]

    def orientations(rows, i):
        if i == 5:
            a = tuple(sorted(rows))
            orbit = {tuple(sorted(T[m] for m in a)) for T in trans}
            if a == min(orbit):
                yield a, len(orbit)*factorial(k)//prod(factorial(s) for s in Counter(a).values())
            return
        groups = [(m, len(list(g))) for m, g in groupby(rows)]
        for ns in product(*(range(s+1) for _, s in groups)):
            if sum(ns) == k//2:
                b = []
                for (m, s), h in zip(groups, ns):
                    b.extend([m]*(s-h) + [m+(1 << i)]*h)
                yield from orientations(b, i+1)

    patterns = list(orientations([0]*k, 0))
    assert sum(w for _, w in patterns) == comb(k, k//2)**5
    print("k, orientation orbits:", k, len(patterns), flush=True)

    L = [v//5*5+(v%5-1)%5 for v in range(n)]
    R = [v//5*5+(v%5+1)%5 for v in range(n)]
    def edge(u, v): return min(u, v), max(u, v)
    E = [edge(5*r+i, 5*s+(i+1)%5) for i in range(5)
         for r in range(k) for s in range(k) if r != s]
    ev = {e:8*n+h+1 for h, e in enumerate(E)}
    assert len(ev) == len(E)
    def X(v, j): return 4*v+j+1
    def A(v, j): return 4*n+X(v, j)
    def good(c, e):
        u, v = e
        return (c[u] != c[v] and len({c[L[u]], c[R[u]], c[v]}) == 2
                and len({c[L[v]], c[R[v]], c[u]}) == 2)

    with Solver(name='g4') as oracle:
        oc = oracle.add_clause
        for v in range(n):
            oc([X(v,j) for j in range(4)])
            for j,h in combinations(range(4),2):
                oc([-X(v,j), -X(v,h)])
            for j in range(4):
                oc([-X(v,j), -X(R[v],j)])
                oc([-A(v,j), -X(v,j)])
                oc([-A(v,j), -X(L[v],j), -X(R[v],j)])
                for h in range(4):
                    if h != j:
                        oc([-A(v,j), -X(L[v],h), X(R[v],h), X(R[v],j)])
        for (u,v),z in ev.items():
            for j in range(4):
                oc([-z, -X(u,j), A(v,j)])
                oc([-z, -X(v,j), A(u,j)])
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

        totals, histogram = Counter(), Counter()
        planted = [v%5 for v in range(n)]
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
                histogram[0] += 1
                continue
            universe = (1 << size)-1
            strides = [prod(lens[:i]) for i in range(5)]
            unions = [{e for o in oo for e in o} for oo in opts]
            with Solver(name='g3') as gen:
                masks, ids, z = [], [], 0
                for h,stride in zip(lens,strides):
                    periodic = universe//((1 << (stride*h))-1)*((1 << stride)-1)
                    masks.append([periodic << (j*stride) for j in range(h)])
                    ids.append(list(range(z+1,z+h+1)))
                    z += h
                    gen.add_clause(ids[-1])
                    for x,y in combinations(ids[-1],2):
                        gen.add_clause([-x,-y])

                live = universe
                for S in range(1,(1 << k)-1,2):
                    clause, crossed = [], 0
                    for i,oo in enumerate(opts):
                        for j,o in enumerate(oo):
                            if any(((S >> (u//5)) ^ (S >> (v//5))) & 1 for u,v in o):
                                clause.append(ids[i][j])
                                crossed |= masks[i][j]
                    gen.add_clause(clause)
                    live &= crossed
                totals['labelled_matchings_seen'] += weight*size
                totals['labelled_connected_seen'] += weight*live.bit_count()

                calls = 0
                while gen.solve():
                    if monotonic()-start >= limit:
                        print('TIME LIMIT at orbit',idx,'completed histogram',dict(histogram),
                              'totals',dict(totals),flush=True)
                        return
                    pos = set(gen.get_model())
                    js = [next(j for j,x in enumerate(ii) if x in pos) for ii in ids]
                    number = sum(j*s for j,s in zip(js,strides))
                    assert live >> number & 1
                    M = {e for i,j in enumerate(js) for e in opts[i][j]}
                    assert len(M)*2 == n and len({v for e in M for v in e}) == n
                    assert all(good(planted,e) for e in M)
                    c = colour(set.union(*unions)) if not calls else None
                    if c is None:
                        c = colour(M)
                        if c is None:
                            print('CANDIDATE k',k,'matching',sorted(M),'rows',rows,
                                  'prior coverage',dict(totals),flush=True)
                            return
                        required = set(M)
                        for es in sorted(unions,key=len,reverse=True):
                            if not all(good(c,e) for e in es):
                                other = colour(required | es)
                                if other is None:
                                    continue
                                c = other
                            required.update(es)
                    bad, badmask = [], 0
                    for i,oo in enumerate(opts):
                        for j,o in enumerate(oo):
                            if not all(good(c,e) for e in o):
                                bad.append(ids[i][j])
                                badmask |= masks[i][j]
                    new = live & badmask
                    assert new != live and not (new >> number & 1)
                    totals['labelled_connected_certified'] += weight*(live.bit_count()-new.bit_count())
                    totals['four_colour_certificates'] += 1
                    live = new
                    gen.add_clause(bad)
                    calls += 1
                assert not live
                histogram[calls] += 1
            if (idx+1)%200 == 0:
                print('completed',idx+1,'coverage',totals['labelled_connected_certified'],
                      'seconds',round(monotonic()-start,1),flush=True)

        assert totals['labelled_connected_certified'] == totals['labelled_connected_seen']
        print('EXHAUSTED',k,dict(totals),'certificates per orbit histogram',dict(sorted(histogram.items())),
              'seconds',round(monotonic()-start,2),flush=True)

run(6)
```
