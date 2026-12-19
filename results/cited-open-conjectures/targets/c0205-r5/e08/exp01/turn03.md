```python
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def probe(a, b, mode):
    # Test whether the two central stars already obstruct minimality,
    # without requiring private cuts on the outer edges of long arms.
    n, X, H = 2, {1}, [(0, 1)]
    for c, count in enumerate((a, b)):
        for t in range(3):
            u = c
            for _ in range(1 + 2*(t < count)):
                v = n
                n += 1
                if u in X:
                    H.append((v, u))
                else:
                    X.add(v)
                    H.append((u, v))
                u = v
    V = range(n)
    full = (1 << n) - 1
    Hset = set(H)
    req = [e for e in H if e == (0,1) or
           (e[0] == 0 and mode in ("left","both")) or
           (e[1] == 1 and mode in ("right","both"))]
    pool, F = IDPool(), []
    def exact(lits, k):
        if k in (0,len(lits)):
            F.extend([[x if k else -x] for x in lits])
        else:
            F.extend(CardEnc.equals(lits, k, vpool=pool,
                                    encoding=EncType.seqcounter).clauses)
    A = {(i,j):pool.id() for i in V for j in V
         if i != j and (i in X or j not in X)}
    for i in V:
        exact([z for (u,v),z in A.items() if u == i],
              3+(i not in X)-sum(u == i for u,v in H))
        exact([z for (u,v),z in A.items() if v == i],
              3+(i in X)-sum(v == i for u,v in H))
    witness = {}
    for u,v in req:
        P,S,Q = [[pool.id() for _ in V] for _ in range(3)]
        witness[u,v] = P,S,Q
        exact(S,2)
        F.extend([[P[u]],[Q[v]]])
        for i in V:
            F.extend([[P[i],S[i],Q[i]],[-P[i],-S[i]],[-S[i],-Q[i]],[-P[i],-Q[i]]])
        F.extend([[-P[i],-Q[j]] for i,j in H if (i,j) != (u,v)])
        F.extend([[-P[i],-Q[j],-z] for (i,j),z in A.items()])
        for shore, endpoint, rev in ((P,u,False),(Q,v,True)):
            for i in V:
                internal = []
                for j in V:
                    e = (j,i) if rev else (i,j)
                    if e in Hset:
                        internal.append(shore[j])
                    elif e in A:
                        z = pool.id()
                        F.extend([[-z,shore[j]],[-z,A[e]]])
                        internal.append(z)
                need = 3 + ((i in X) if rev else (i not in X)) - 2 - (i == endpoint)
                if need == 1:
                    F.append([-shore[i],*internal])
                elif need == 2:
                    for t in range(len(internal)):
                        F.append([-shore[i],*internal[:t],*internal[t+1:]])
    for e,f in combinations(req,2):
        t = 0 if e[1] == f[1] else 2 if e[0] == f[0] else None
        if t is not None:
            F.extend([[-witness[e][t][i],-witness[f][t][i]] for i in V])

    def bits(m):
        while m:
            z = m & -m
            yield z.bit_length()-1
            m ^= z
    def reach(rows,live,r):
        seen = todo = 1 << r
        while todo:
            z = todo & -todo
            todo ^= z
            more = rows[z.bit_length()-1] & live & ~seen
            todo |= more
            seen |= more
        return seen
    dels = [sum(1<<i for i in d) for k in range(3) for d in combinations(V,k)]
    with Solver(name="cadical195",bootstrap_with=F) as solver:
        count = 0
        while solver.solve():
            count += 1
            pos = {z for z in solver.get_model() if z > 0}
            arcs = Hset | {e for e,z in A.items() if z in pos}
            rows = [sum(1<<v for u,v in arcs if u == i) for i in V]
            cols = [sum(1<<u for u,v in arcs if v == i) for i in V]
            assert all(rows[i].bit_count() == 3+(i not in X) and
                       cols[i].bit_count() == 3+(i in X) for i in V)
            violated = set()
            for s in dels:
                live = full ^ s
                r = next(bits(live))
                for rev,adj in enumerate((rows,cols)):
                    z = reach(adj,live,r)
                    if z != live:
                        w = live ^ z
                        violated.add((w,z) if rev else (z,w))
            if violated:
                for p,q in violated:
                    solver.add_clause([A[i,j] for i in bits(p) for j in bits(q) if (i,j) in A])
                continue
            cert = []
            for i,j in H:
                rows[i] ^= 1<<j
                for s in dels:
                    if s.bit_count() != 2 or s & ((1<<i)|(1<<j)):
                        continue
                    p = reach(rows,full^s,i)
                    if not (p>>j)&1:
                        q = full ^ (p|s)
                        assert {(u,v) for u,v in arcs if (p>>u)&1 and (q>>v)&1} == {(i,j)}
                        cert.append(((i,j),p,s,q))
                        break
                rows[i] ^= 1<<j
            assert set(req) <= {e for e,*_ in cert}
            print((a,b),mode,"STRONG",len(cert),"of",len(H),"heavy arcs critical",flush=True)
            if len(cert) == len(H) or ((a,b) == (3,3) and mode == "center"):
                print("X",sorted(X),"rows",rows,"strong deletion sets",len(dels),
                      "private heavy cuts (edge,P,S,Q)",cert,flush=True)
            return
        print((a,b),mode,"EXHAUSTED; rejected models",count,flush=True)

ctx = get_context("fork")
profiles = sorted(((a,b) for a in range(4) for b in range(a,4) if a+b >= 2),
                  key=lambda p:(sum(p),p))
jobs = [(a,b,m) for a,b in profiles for m in ("both","left","right")
        if m != "right" or a != b]
for a,b,m in [(3,3,"center"),*jobs]:
    p = ctx.Process(target=probe,args=(a,b,m))
    p.start()
    p.join(11)
    if p.is_alive():
        p.terminate()
        p.join()
        print((a,b),m,"TIMEOUT",flush=True)
    elif p.exitcode:
        print((a,b),m,"ERROR",p.exitcode,flush=True)

scratch = Path("/home/runner/work/_temp/w/three_arms_2xuvbjoe")
if (scratch/"experiment.py").is_file():
    (scratch/"experiment.py").unlink()
    cache = scratch/"__pycache__"
    if cache.is_dir():
        import sys
        (cache/f"experiment.{sys.implementation.cache_tag}.pyc").unlink(missing_ok=True)
        if not any(cache.iterdir()):
            cache.rmdir()
    if not any(scratch.iterdir()):
        scratch.rmdir()
```
