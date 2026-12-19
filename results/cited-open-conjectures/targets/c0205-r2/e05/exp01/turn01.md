```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def reach(rows, u, allowed):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def search(m, seconds):
    start = monotonic()
    n = 2*m+1
    V = range(n)
    full = (1 << n)-1
    X, Y = range(1,m+1), range(m+1,n)
    out = [4 if u in Y else 3 for u in V]
    ind = [4 if u in X else 3 for u in V]
    pos = lambda u,v: 1 << (u*n+v)
    Hdomain = sum(pos(u,v) for u in Y for v in X)
    free = sum(pos(u,v) for u in V for v in V if u != v) & ~Hdomain
    row = [free & (full << (n*u)) for u in V]
    col = [free & sum(pos(u,v) for u in V) for v in V]
    dels = [sum(1 << i for i in ss) for k in range(3)
            for ss in combinations(V,k)]
    cuts = []
    for S in dels:
        if S.bit_count() != 2:
            continue
        live = full ^ S
        a = (live-1) & live
        while a:
            b = live ^ a
            if min(a.bit_count(),b.bit_count()) >= 2:
                rect = sum(b << (i*n) for i in bits(a))
                f = rect & free
                cuts.append((rect & Hdomain, f,
                             [(i,(f & row[i]).bit_count()) for i in bits(a)],
                             [(j,(f & col[j]).bit_count()) for j in bits(b)]))
            a = (a-1) & live

    P = list(permutations(range(m)))
    actions = []
    for p in P:
        for q in P:
            trans = (0,)+tuple(1+j for j in p)+tuple(1+m+j for j in q)
            img = [1 << (m*q[i]+p[j]) for i in range(m) for j in range(m)]
            actions.append((trans,img))
    stats, hist, sample = Counter(), Counter(), []
    done = set()

    def forest(es):
        parent = list(range(2*m))
        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i
        for e in es:
            i,j = divmod(e,m)
            a,b = root(i),root(m+j)
            if a == b:
                return False
            parent[a] = b
        return True

    def finish(status):
        print("ORDER",n,status,"stats",dict(stats),"rank_hist",dict(sorted(hist.items())),
              "seconds",round(monotonic()-start,2),flush=True)
        print("SEEDS",n,sorted(sample)[:32],flush=True)

    for h in range(2*m):
        for es in combinations(range(m*m),h):
            if monotonic()-start >= seconds:
                finish("TIME_LIMIT")
                return
            core = sum(1 << i for i in es)
            if core in done:
                continue
            aut = []
            for trans,img in actions:
                c = sum(img[i] for i in es)
                done.add(c)
                if c == core:
                    aut.append(trans)
            if not forest(es):
                continue
            stats["forest_classes"] += 1
            H = sum(pos(1+m+e//m,1+e%m) for e in es)
            hr = [(H >> (n*i)) & full for i in V]
            ro = [out[i]-hr[i].bit_count() for i in V]
            ci = [ind[j]-sum((r >> j)&1 for r in hr) for j in V]
            so = [row[i].bit_count()-ro[i] for i in V]
            si = [col[j].bit_count()-ci[j] for j in V]
            if min(ro+ci+so+si) < 0:
                continue
            witness = {1 << e:set() for e in bits(H)}
            strong = set()
            for hc,f,rc,cc in cuts:
                cross = hc & H
                if cross & (cross-1):
                    continue
                if any(c > so[i] for i,c in rc) or any(c > si[j] for j,c in cc):
                    continue
                if cross:
                    witness[cross].add(f)
                else:
                    strong.add(f)
            if any(not opts for opts in witness.values()):
                continue
            stats["witness_feasible_classes"] += 1
            cnf = []
            def exact(mask,k):
                vs = [e+1 for e in bits(mask)]
                cnf.extend([-x for x in t] for t in combinations(vs,k+1))
                cnf.extend(list(t) for t in combinations(vs,len(vs)-k+1))
            for i in V:
                exact(row[i],ro[i])
                exact(col[i],ci[i])
            cnf.extend([e+1 for e in bits(f)] for f in strong)
            aux = n*n
            for opts in witness.values():
                select = []
                for f in sorted(opts):
                    aux += 1
                    select.append(aux)
                    cnf.extend([-aux,-e-1] for e in bits(f))
                cnf.append(select)
            with Glucose4(bootstrap_with=cnf) as sat:
                while True:
                    if monotonic()-start >= seconds:
                        finish("TIME_LIMIT")
                        return
                    sat.conf_budget(3000)
                    r = sat.solve_limited()
                    if r is None:
                        continue
                    if not r:
                        stats["exhausted_SAT_classes"] += 1
                        break
                    positive = set(x for x in sat.get_model() if x > 0)
                    rows = tuple(hr[i] | sum(1 << j for j in V
                                 if (free & pos(i,j)) and i*n+j+1 in positive) for i in V)
                    assert [r.bit_count() for r in rows] == out
                    assert [sum((r >> j)&1 for r in rows) for j in V] == ind
                    for S in dels:
                        live = full ^ S
                        assert all(reach(rows,u,live) == live for u in bits(live))
                    bad = []
                    for u in V:
                        for v in bits(rows[u]):
                            d = list(rows)
                            d[u] ^= 1 << v
                            ws = [S for S in dels if not (S & ((1<<u)|(1<<v)))
                                  and not (reach(d,u,full^S) & (1<<v))]
                            assert ws
                            if out[u] > 3 and ind[v] > 3 and all(S & 1 for S in ws):
                                bad.append((u,v))
                    score = len(bad)
                    stats["verified_nonisomorphic"] += 1
                    hist[score] += 1
                    sample.append((score,rows))
                    sample = sorted(sample)[:32]
                    # Equal total degree makes blocking the present free arcs sufficient.
                    orbit = {tuple(sorted(t[u]*n+t[v]+1 for u in V for v in bits(rows[u])
                                          if free & pos(u,v))) for t in aut}
                    for model in orbit:
                        sat.add_clause([-x for x in model])
                    if stats["verified_nonisomorphic"] >= 96:
                        finish("SAMPLE_LIMIT")
                        return
    finish("EXHAUSTIVE_USING_FOREST_LEMMA")

search(3,55)
search(4,215)
```
