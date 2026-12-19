```python
from itertools import combinations
from multiprocessing import get_context
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def run(a, b, center_only, models):
    X = {1}
    H = [(0, 1)]
    n = 2
    for c, long_count in enumerate((a, b)):
        for arm in range(3):
            u = c
            for _ in range(3 if arm < long_count else 1):
                v = n
                n += 1
                if u in X:
                    H.append((v, u))
                else:
                    X.add(v)
                    H.append((u, v))
                u = v
    V = range(n)
    Y = set(V) - X
    heavy = set(H)
    required = H[:1] if center_only else H
    mode = "CENTER ONLY" if center_only else "ALL HEAVY"
    full = (1 << n) - 1
    assert len(X) == len(Y) == n // 2 and len(heavy) == n - 1

    pool = IDPool()
    F = []
    def exact(lits, k):
        assert 0 <= k <= len(lits)
        if k == 0 or k == len(lits):
            F.extend([[z if k else -z] for z in lits])
        else:
            F.extend(CardEnc.equals(lits, k, vpool=pool,
                                    encoding=EncType.seqcounter).clauses)

    A = {(i,j): pool.id() for i in V for j in V
         if i != j and not (i in Y and j in X)}
    for i in V:
        exact([z for (u,v),z in A.items() if u == i],
              3 + (i in Y) - sum(u == i for u,v in H))
        exact([z for (u,v),z in A.items() if v == i],
              3 + (i in X) - sum(v == i for u,v in H))

    # Direct private-cut encoding: no fragment lemma, symmetry breakers,
    # matching assumption, or internal-support inequalities.
    cuts = {}
    for e in required:
        p = [pool.id() for i in V]
        s = [pool.id() for i in V]
        cuts[e] = p,s
        exact(s, 2)
        F.extend([[p[e[0]]], [-p[e[1]]], [-s[e[1]]]])
        F.extend([[-p[i],-s[i]] for i in V])
        F.extend([[-p[i],p[j],s[j]] for i,j in H if (i,j) != e])
        F.extend([[-p[i],-z,p[j],s[j]] for (i,j),z in A.items()])

    def bits(m):
        while m:
            z = m & -m
            yield z.bit_length() - 1
            m ^= z

    def reach(adj, live, root):
        seen = todo = 1 << root
        while todo:
            z = todo & -todo
            todo ^= z
            more = adj[z.bit_length()-1] & live & ~seen
            todo |= more
            seen |= more
        return seen

    dels = [sum(1 << i for i in T) for k in range(3) for T in combinations(V,k)]
    with Solver(name="cadical195", bootstrap_with=F) as solver:
        added = set()
        while solver.solve():
            models.value += 1
            pos = {z for z in solver.get_model() if z > 0}
            arcs = heavy | {e for e,z in A.items() if z in pos}
            rows = [sum(1<<j for u,j in arcs if u == i) for i in V]
            cols = [sum(1<<u for u,j in arcs if j == i) for i in V]
            assert all(rows[i].bit_count() == 3+(i in Y) and
                       cols[i].bit_count() == 3+(i in X) for i in V)
            assert {(i,j) for i,j in arcs if i in Y and j in X} == heavy

            violated = set()
            for s in dels:
                live = full ^ s
                root = next(bits(live))
                for rev,adj in enumerate((rows,cols)):
                    U = reach(adj,live,root)
                    if U != live:
                        W = live ^ U
                        violated.add((W,U) if rev else (U,W))
            if violated:
                for P,Q in violated:
                    assert (P,Q) not in added
                    assert not any((P>>i)&1 and (Q>>j)&1 for i,j in arcs)
                    solver.add_clause([A[i,j] for i in bits(P) for j in bits(Q)
                                       if (i,j) in A])
                added.update(violated)
                continue

            cert = []
            for e,(p,s) in cuts.items():
                P,S = [sum(1<<i for i in V if side[i] in pos) for side in (p,s)]
                Q = full ^ (P|S)
                assert not P&S and S.bit_count() == 2
                assert {(i,j) for i,j in arcs if (P>>i)&1 and (Q>>j)&1} == {e}
                cert.append((e,P,S,Q))
            critical = set()
            for i,j in arcs:
                rows[i] ^= 1<<j
                if any(not (reach(rows,full^s,i) & (1<<j))
                       for s in dels if not s & ((1<<i)|(1<<j))):
                    critical.add((i,j))
                rows[i] ^= 1<<j
            assert set(required) | (arcs-heavy) <= critical
            print(mode, (a,b), "FEASIBLE", "models", models.value,
                  "strong deletion sets",len(dels),"critical",len(critical),
                  "of",len(arcs),"center cut",cert[0],flush=True)
            if critical == arcs:
                # Recover any cuts not requested in a center-only solve.
                for i,j in H:
                    if (i,j) in cuts:
                        continue
                    rows[i] ^= 1<<j
                    for s in dels:
                        if s.bit_count() != 2 or s & ((1<<i)|(1<<j)):
                            continue
                        P = reach(rows,full^s,i)
                        if not P & (1<<j):
                            Q = full ^ (P|s)
                            assert {(u,v) for u,v in arcs
                                    if (P>>u)&1 and (Q>>v)&1} == {(i,j)}
                            cert.append(((i,j),P,s,Q))
                            break
                    rows[i] ^= 1<<j
                assert len(cert) == n-1
                print("COUNTEREXAMPLE", "X",sorted(X),"rows",rows,
                      "private cuts (edge,P,S,Q)",cert,flush=True)
            return
        print(mode,(a,b),"EXHAUSTED","rejected models",models.value,
              "violated cuts added",len(added),flush=True)

ctx = get_context("fork")
profiles = sorted(((a,b) for a in range(4) for b in range(a,4) if a+b >= 2),
                  key=lambda p:(sum(p),p))
for center_only, seconds in [(False,27),(True,6)]:
    for a,b in profiles:
        models = ctx.RawValue("i",0)
        p = ctx.Process(target=run,args=(a,b,center_only,models))
        p.start()
        p.join(seconds)
        if p.is_alive():
            p.terminate()
            p.join()
            print("CENTER ONLY" if center_only else "ALL HEAVY",(a,b),
                  "TIMEOUT","models examined",models.value,flush=True)
        elif p.exitcode:
            print("ERROR",(a,b),p.exitcode,flush=True)
```
