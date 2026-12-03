```python
from itertools import combinations, product
from collections import defaultdict, Counter
from time import monotonic
from tempfile import NamedTemporaryFile
import json
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def mask(it):
    return sum(1 << i for i in it)

def port_orbits(k):
    m = k + 4
    group = []
    for a, b in product((False, True), repeat=2):
        f = list(range(4))[::(-1 if a else 1)]
        g = list(range(4, m))[::(-1 if b else 1)]
        group.append(f + g)
        if k == 4:
            group.append(g + f)
    orbits = Counter()
    for P in combinations(range(m), k):
        orbits[min(mask(f[i] for i in P) for f in group)] += 1
    return sorted(orbits.items())

def catalog(k):
    m = k + 4
    M = (1 << m) - 1
    E = [(i, i+1) for i in range(m-1) if i != 3]
    adj = [0]*m
    for i, j in E:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    deg = [a.bit_count() for a in adj]
    bc = [z.bit_count() for z in range(M+1)]
    nb = [0]*(M+1)
    cap = [m]*(M+1)
    sub = [[[] for _ in range(m+1)] for _ in range(M+1)]
    for z in range(M+1):
        for i in bits(z):
            nb[z] |= adj[i]
            cap[z] = min(cap[z], m-1-(k+1-deg[i]))
        t = z
        while True:
            sub[z][bc[t]].append(t)
            if not t:
                break
            t = (t-1) & z

    # In the column-swapped symmetric matrix each side is (low, high).
    # I+U prohibits a low index opposite the same high index.
    out = []
    for i, j in E:
        W = []
        for H in range(1, M+1):
            if not H >> i & 1:
                continue
            other = nb[H ^ (1 << i)]
            for J in range(1, M+1):
                if adj[i] & J != 1 << j or other & J:
                    continue
                need = 2*m-k+1-bc[H]-bc[J]
                for a in range(max(0, need-min(m-bc[H],cap[H])),
                               min(need, m-bc[J], cap[J])+1):
                    b = need-a
                    if (a and bc[J] > m-k) or (b and bc[H] > m-k):
                        continue
                    for L in sub[M^J][a]:
                        for B in sub[M^H][b]:
                            if bc[L|B] > cap[H&J]:
                                continue
                            ban = L&B
                            if ban and bc[H|J] >= m-k:
                                continue
                            req = (L if bc[J] == m-k else 0) | (B if bc[H] == m-k else 0)
                            if req & ban or bc[req] > k or m-bc[ban] < k:
                                continue
                            W.append(((H << m)|L, (J << m)|B, req, ban))
        out.append(W)
    return E, deg, out

def reach(rows, seed, live):
    seen = todo = 1 << seed
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def search(k, P, E, deg, cat, seconds):
    m = k+4
    n = 2*m
    full = (1 << n)-1
    pool = IDPool()
    U = {(i,j):pool.id(('U',i,j)) for i in range(m) for j in range(m) if i != j}
    cnf = []

    def exact(lits, d):
        for t in combinations(lits, d+1):
            cnf.append([-x for x in t])
        for t in combinations(lits, len(lits)-d+1):
            cnf.append(list(t))

    def one(lits):
        cnf.append(lits)
        if len(lits) > 1:
            cnf.extend(CardEnc.atmost(lits, bound=1, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)

    for i in range(m):
        exact([U[i,j] for j in range(m) if j != i], k-((P >> i)&1))
        exact([U[j,i] for j in range(m) if j != i], k+1-deg[i])

    domains = []
    incidence = defaultdict(list)
    for e, ((i,j), templates) in enumerate(zip(E,cat)):
        ab, ba = defaultdict(list), defaultdict(list)
        for A,B,req,ban in templates:
            if req & ~P or ban & P:
                continue
            ab[A].append(B)
            ba[B].append(A)
        domains.append(sum(map(len,ab.values())))
        if not ab:
            return 'UNSAT-empty', domains, 0, 0
        sides = [[pool.id(('side',e,t,v)) for v in range(n)] for t in range(2)]
        incidence[i].append(sides[1])
        incidence[j].append(sides[0])
        opts = []
        for t, rel in enumerate((ab,ba)):
            opt = {A:pool.id(('opt',e,t,A)) for A in rel}
            one(list(opt.values()))
            for A,s in opt.items():
                for v in bits(A):
                    cnf.append([-s,sides[t][v]])
            opts.append(opt)
        for A,Bs in ab.items():
            cnf.append([-opts[0][A]]+[opts[1][B] for B in Bs])
        for B,As in ba.items():
            cnf.append([-opts[1][B]]+[opts[0][A] for A in As])
        # Every possible internal arc appears twice in the symmetric matrix.
        for (u,v),z in U.items():
            cnf.append([-sides[0][u],-sides[1][m+v],-z])
            cnf.append([-sides[0][m+v],-sides[1][u],-z])
    for ends in incidence.values():
        for a,b in combinations(ends,2):
            for x,y in zip(a,b):
                cnf.append([-x,-y])

    deletions = [mask(s) for d in range(k) for s in combinations(range(n),d)]
    assert len(deletions) == {3:106,4:697}[k]
    fixed = [(i,m+i) for i in bits(P)]
    for i,j in E:
        fixed.extend(((m+i,j),(m+j,i)))
    rounds = lazy = 0
    deadline = min(start+275, monotonic()+seconds)
    with Solver(name='g4', bootstrap_with=cnf) as sat:
        while monotonic() < deadline:
            sat.conf_budget(2500)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                return 'UNSAT', domains, rounds, lazy
            rounds += 1
            model = set(sat.get_model())
            arcs = list(fixed)
            for (i,j),z in U.items():
                if z in model:
                    arcs.extend(((i,j),(m+j,m+i)))
            rows,back = [0]*n,[0]*n
            for u,v in arcs:
                assert u != v and not rows[u] >> v & 1
                rows[u] |= 1 << v
                back[v] |= 1 << u
            pairs = [(r.bit_count(),b.bit_count()) for r,b in zip(rows,back)]
            assert pairs == [(k,k+1)]*m+[(k+1,k)]*m
            bad = set()
            for S in deletions:
                live = full ^ S
                root = (live & -live).bit_length()-1
                for direction,rr in enumerate((rows,back)):
                    A = reach(rr,root,live)
                    if A == live:
                        continue
                    B = live ^ A
                    if direction:
                        A,B = B,A
                    assert not any((A>>u)&(B>>v)&1 for u,v in fixed)
                    clause = tuple(z for (i,j),z in U.items()
                                   if ((A>>i)&(B>>j)&1) or ((A>>(m+j))&(B>>(m+i))&1))
                    assert all(z not in model for z in clause)
                    bad.add(clause)
            if bad:
                for clause in sorted(bad):
                    sat.add_clause(list(clause))
                lazy += len(bad)
                continue

            cert = []
            for u,v in sorted(arcs):
                rr = rows.copy()
                rr[u] ^= 1 << v
                for S in deletions:
                    if S & ((1<<u)|(1<<v)):
                        continue
                    A = reach(rr,u,full^S)
                    if not A >> v & 1:
                        cert.append([u,v,S,A])
                        break
                else:
                    raise AssertionError(('noncritical',u,v))
            hit = dict(k=k, numbering='x_i=i, y_i=m+i, indices zero-based',
                       path_edges=E, ports=list(bits(P)),
                       U_rows=[rows[i]&((1<<m)-1) for i in range(m)],
                       degree_pairs=pairs, passed_deletions=len(deletions),
                       certificate_format='[tail,head,deleted mask,reachable mask]',
                       certificates=cert)
            with NamedTemporaryFile(mode='w',prefix='self_converse_hit_',suffix='.json',
                                    delete=False) as f:
                json.dump(hit,f)
                print('CERTIFICATE',f.name,json.dumps(hit),flush=True)
            return 'HIT', domains, rounds, lazy
    return 'UNKNOWN', domains, rounds, lazy

def experiment():
    pending = []
    counts = Counter()
    for k in (3,4):
        E,deg,cat = catalog(k)
        orbits = port_orbits(k)
        print('k',k,'raw rectangular domains',list(map(len,cat)),
              'port orbits',len(orbits),'labelled',sum(w for _,w in orbits),flush=True)
        for P,w in orbits:
            if monotonic()-start > 268:
                print('GLOBAL LIMIT',flush=True)
                return
            result,dom,r,l = search(k,P,E,deg,cat,6)
            print(k,tuple(i+1 for i in bits(P)),'orbit',w,result,'domains',dom,
                  'models',r,'lazy clauses',l,flush=True)
            if result == 'HIT':
                return
            if result == 'UNKNOWN':
                pending.append((k,P,w,E,deg,cat))
            else:
                counts[k] += w
    for ix,(k,P,w,E,deg,cat) in enumerate(pending):
        remaining = 270-(monotonic()-start)
        if remaining < 2:
            break
        result,dom,r,l = search(k,P,E,deg,cat,remaining/(len(pending)-ix))
        print('retry',k,tuple(i+1 for i in bits(P)),result,'models',r,'lazy clauses',l,flush=True)
        if result == 'HIT':
            return
        if result.startswith('UNSAT'):
            counts[k] += w
    print('excluded labelled port sets',dict(counts),'elapsed',round(monotonic()-start,2),flush=True)

experiment()
```
