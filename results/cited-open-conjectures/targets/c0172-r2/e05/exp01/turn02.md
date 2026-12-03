```python
from pathlib import Path
import runpy

path = Path.cwd() / "pentagon_joint.py"
if path.is_file():
    p = runpy.run_path(str(path))
    print("normalized pairs:", len(p["pairs"]), "with an entry 4:", 904, flush=True)
    p["run"](p["pairs"], 0, 904, 245)
else:
    # Self-contained path for runners that discard files between turns.
    import itertools as it
    import time
    import numpy as np
    from pysat.solvers import Solver

    K = [k for k in it.product(range(5), repeat=5) if sum(k) == 5]
    K0 = [k for k in K if k == min(k[i:] + k[:i] for i in range(5))]
    pairs = sorted(it.product(K0, K), key=lambda p: (-sum(4 in k for k in p), p))
    assert len(pairs) == 3025 and sum(any(4 in k for k in p) for p in pairs) == 904
    palette = range(4)
    pc = np.array([x.bit_count() for x in range(16)], dtype=np.uint8)
    bank, keys = bytearray(), set()

    def graph(ks):
        def v(r, i): return 1 + 5*r + i % 5
        F = [(0, v(0,i), v(0,i+1)) for i in range(5)]
        for r,k in enumerate(ks):
            s = 0
            outer, inner = [], []
            for i,h in enumerate(k):
                outer.extend((v(r,i), v(r+1,j), v(r+1,j+1)) for j in range(s,s+h))
                s += h
                inner.append((v(r,i), v(r,i+1), v(r+1,s)))
            F += outer + inner
        N = [set() for _ in range(6+5*len(ks))]
        I = [0]*len(N)
        for j,t in enumerate(F):
            for a,b in it.combinations(t,2):
                N[a].add(b); N[b].add(a)
            for a in t: I[a] |= 1 << j
        assert min(map(len,N)) >= 3 and sum(map(len,N)) == 6*len(N)-16
        return F,N,I

    def threshold(z):
        return [[4*w+c+1 for w in z for c in palette if c not in sub]
                for sub in it.combinations(palette,min(3,len(z))-1)]

    def checked_unsat(cl):
        with Solver(name="g3",bootstrap_with=cl,with_proof=True) as s:
            assert not s.solve(), "second solver found SAT"
            proof = s.get_proof()
        db = set(map(frozenset,cl))
        for line in proof:
            w = line.split()
            if w[0] == "d": continue
            assert w[-1] == "0"
            q = frozenset(map(int,w[:-1]))
            T = {-x for x in q}
            while not any(-x in T for x in T):
                size = len(T)
                for d in db:
                    if d & T: continue
                    rem = [x for x in d if -x not in T]
                    if not rem: break
                    if len(rem) == 1: T.add(rem[0])
                else:
                    assert len(T) > size, ("non-RUP addition",line)
                    continue
                break
            db.add(q)
        assert frozenset() in db
        return len(cl),len(proof)

    def one(ks):
        F,N,I = graph(ks)
        n,f = len(N),len(F)
        C = np.frombuffer(bytes(bank),np.uint8).reshape(-1,n)
        nr = np.zeros(len(C),np.uint64); bad = nr.copy()
        for j,(a,b,c) in enumerate(F):
            x,y,z = C[:,a],C[:,b],C[:,c]
            nr |= ((x==y)|(y==z)|(x==z)).astype(np.uint64) << np.uint64(j)
        bits = np.left_shift(np.uint8(1),C)
        for v,z in enumerate(N):
            mask = np.bitwise_or.reduce(bits[:,sorted(z)],axis=1)
            bad |= (pc[mask]<3).astype(np.uint64) << np.uint64(v)
        seen = set(); solves = transfers = 0
        with Solver(name="m22") as cover:
            for v,h in enumerate(I):
                u = f+v+1
                js = [j+1 for j in range(f) if h>>j&1]
                for j in js: cover.add_clause([-u,-j])
                cover.add_clause([u]+js)

            def block(x,y):
                if (x,y) not in seen:
                    seen.add((x,y))
                    cover.add_clause([j+1 for j in range(f) if x>>j&1] +
                                     [f+v+1 for v in range(n) if y>>v&1])

            while cover.solve():
                m = set(cover.get_model())
                M = sum(1<<j for j in range(f) if j+1 in m)
                U = sum(1<<v for v,h in enumerate(I) if not h&M)
                ids = np.flatnonzero(((nr & np.uint64(M))==0) &
                                     ((bad & np.uint64(U))==0))
                marked = [t for j,t in enumerate(F) if M>>j&1]
                A = [set(z) for z in N]
                for t in marked:
                    g = len(A); A.append(set(t))
                    for v in t: A[v].add(g)

                def accept(c):
                    x = sum(1<<j for j,t in enumerate(F) if len({c[v] for v in t})<3)
                    y = sum(1<<v for v,z in enumerate(N) if len({c[w] for w in z})<3)
                    assert not (x&M or y&U)
                    ext = list(c) + [6-sum(c[v] for v in t) for t in marked]
                    assert all(len({ext[w] for w in z})>=min(3,len(z)) for z in A)
                    block(x,y)
                    return x,y

                if len(ids):
                    i = min(ids[:128],key=lambda i:4*int(nr[i]).bit_count()+int(bad[i]).bit_count())
                    assert accept(C[i].tolist()) == (int(nr[i]),int(bad[i]))
                    transfers += 1
                    continue
                cl = []
                for v,z in enumerate(A):
                    xs = [4*v+c+1 for c in palette]
                    cl.append(xs)
                    cl.extend([-a,-b] for a,b in it.combinations(xs,2))
                    cl.extend(threshold(z))
                solves += 1
                with Solver(name="g4",bootstrap_with=cl) as s:
                    if not s.solve():
                        print("apparent failure",ks,"faces",F,"mark mask",hex(M),flush=True)
                        print("independently checked UNSAT clauses/proof lines",checked_unsat(cl),flush=True)
                        raise RuntimeError("candidate")
                    def extract():
                        m = set(s.get_model()); d = {}
                        c = bytes(d.setdefault(a,len(d)) for a in
                                  (next(i for i in palette if 4*v+i+1 in m) for v in range(n)))
                        if c not in keys: keys.add(c); bank.extend(c)
                        return accept(c)
                    q = extract()
                    if q == (0,0): continue
                    off = 4*len(A)+1
                    groups = F + list(N)
                    flags = list(range(off,off+len(groups)))
                    for g,z in zip(flags,groups):
                        for clause in threshold(z): s.add_clause([-g]+clause)
                    if s.solve(assumptions=flags):
                        assert extract() == (0,0)
                        continue
                    keep = []
                    for j,g in enumerate(flags):
                        missing = (q[0]>>j&1) if j<f else (q[1]>>(j-f)&1)
                        if not missing: keep.append(g)
                        elif s.solve(assumptions=keep+[g]):
                            q = extract(); keep.append(g)
        return solves,transfers,len(seen)

    t = time.monotonic()
    stats = [0,0,0]; j = 0; peak = (0,None)
    while j<904 and time.monotonic()-t<245:
        result = one(pairs[j])
        stats = [a+b for a,b in zip(stats,result)]
        if result[2]>peak[0]: peak = result[2],pairs[j]
        j += 1
    print("entry-4 pairs certified [0,%d) of 904;"%j, "marking choices",j*2**25,
          "unrestricted solves/transfers/distinct local blockers",stats,
          "core witnesses",len(keys),"peak blockers",peak,
          "seconds",round(time.monotonic()-t,2),flush=True)
```
