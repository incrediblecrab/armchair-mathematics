```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="three_arms_", dir=".")).resolve()
module = work / "experiment.py"
module.write_text(r'''
from itertools import combinations
from multiprocessing import get_context
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def tree(a, b):
    # 0=L, 1=R; on each side number the long arms first, outward.
    X = {1}
    H = [(0, 1)]
    arms = [[], []]
    n = 2
    for c, count in enumerate((a, b)):
        for t in range(3):
            arm = []
            u = c
            for _ in range(3 if t < count else 1):
                v = n
                n += 1
                if u in X:
                    H.append((v, u))
                else:
                    X.add(v)
                    H.append((u, v))
                arm.append(v)
                u = v
            arms[c].append(arm)
    return n, X, H, arms

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def reach(rows, allowed, root):
    seen = todo = 1 << root
    while todo:
        z = todo & -todo
        todo ^= z
        new = rows[z.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def search(a, b, engine="cadical195", support=True):
    n, X, H, arms = tree(a, b)
    V = range(n)
    Y = set(V) - X
    heavy = set(H)
    full = (1 << n) - 1
    pool = IDPool()
    fresh = pool.id
    cnf = []
    add = cnf.append
    A = {(i,j): fresh() for i in V for j in V
         if i != j and not (i in Y and j in X)}
    def exact(lits, k):
        if not 0 <= k <= len(lits):
            add([])
        elif k in (0, len(lits)):
            for x in lits:
                add([x if k else -x])
        else:
            cnf.extend(CardEnc.equals(lits, k, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    dout = [3 if i in X else 4 for i in V]
    din = [4 if i in X else 3 for i in V]
    for i in V:
        exact([z for (u,v),z in A.items() if u == i],
              dout[i] - sum(u == i for u,v in H))
        exact([z for (u,v),z in A.items() if v == i],
              din[i] - sum(v == i for u,v in H))

    shores = {}
    for u,v in H:  # First witness is for L -> R.
        P,S,Q = ([fresh() for _ in V] for side in range(3))
        shores[u,v] = P,S,Q
        add([P[u]])
        add([Q[v]])
        exact(S, 2)
        for i in V:
            add([P[i],S[i],Q[i]])
            add([-P[i],-S[i]])
            add([-S[i],-Q[i]])
            add([-P[i],-Q[i]])
        for i,j in H:
            if (i,j) != (u,v):
                add([-P[i],-Q[j]])
        for (i,j),z in A.items():
            add([-P[i],-Q[j],-z])

        # An internal out-neighbour is needed in P, and an internal
        # in-neighbour in Q. A nonendpoint of degree four needs two.
        if support:
            for side,reverse,degree,endpoint in ((P,False,dout,u),(Q,True,din,v)):
                for i in V:
                    lits = []
                    for j in V:
                        ij = (j,i) if reverse else (i,j)
                        if ij in heavy:
                            lits.append(side[j])
                        elif ij in A:
                            d = fresh()
                            add([-d,A[ij]])
                            add([-d,side[j]])
                            add([d,-A[ij],-side[j]])
                            lits.append(d)
                    k = degree[i] - 2 - (i == endpoint)
                    if k == 1:
                        add([-side[i], *lits])
                    elif k == 2:
                        if len(lits) < 2:
                            add([-side[i]])
                        else:
                            for t in range(len(lits)):
                                add([-side[i], *lits[:t], *lits[t+1:]])
                    else:
                        assert k == 0

    # Lemma 2.1: disjoint tail shores at a common heavy head;
    # disjoint head shores at a common heavy tail.
    for e,f in combinations(H,2):
        side = 0 if e[1] == f[1] else 2 if e[0] == f[0] else None
        if side is not None:
            for i in V:
                add([-shores[e][side][i],-shores[f][side][i]])

    # Lex leaders for swaps of equal-length arms, including the center
    # cut in the relabeled object. Nothing assumes a forward matching.
    for group in arms:
        for left,right in zip(group,group[1:]):
            if len(left) != len(right):
                continue
            perm = list(V)
            for i,j in zip(left,right):
                perm[i],perm[j] = j,i
            pairs = [(side[i],side[perm[i]]) for side in
                     (shores[0,1][0],shores[0,1][2]) for i in V]
            pairs.extend((z,A[perm[i],perm[j]]) for (i,j),z in A.items())
            guard = []
            for x,y in pairs:
                if x == y:
                    continue
                add(guard+[-x,y])
                g = fresh()
                add(guard+[-x,g])
                add(guard+[y,g])
                guard = [-g]

    dels = [sum(1 << i for i in s) for k in range(3)
            for s in combinations(V,k)]
    solver = Solver(name=engine, bootstrap_with=cnf)
    expanded = set()
    tested = 0

    def expansion(U, reverse):
        key = (U,reverse)
        if key in expanded:
            return
        expanded.add(key)
        boundary = []
        fixed = 0
        for j in bits(full ^ U):
            pairs = [(j,i) if reverse else (i,j) for i in bits(U)]
            if any(e in heavy for e in pairs):
                fixed += 1
                continue
            possible = [A[e] for e in pairs if e in A]
            if len(possible) == 1:
                boundary.extend(possible)
            elif possible:
                z = fresh()
                solver.add_clause([-z,*possible])
                boundary.append(z)
        k = min(3,n-U.bit_count()) - fixed
        if k > len(boundary):
            solver.add_clause([])
        elif k > 0:
            solver.append_formula(CardEnc.atleast(boundary,k,vpool=pool,
                                  encoding=EncType.seqcounter).clauses)

    while solver.solve():
        tested += 1
        pos = set(z for z in solver.get_model() if z > 0)
        arcs = heavy | {e for e,z in A.items() if z in pos}
        rows = [sum(1<<j for i2,j in arcs if i2 == i) for i in V]
        cols = [sum(1<<i for i,j2 in arcs if j2 == j) for j in V]
        assert [m.bit_count() for m in rows] == dout
        assert [m.bit_count() for m in cols] == din
        old = len(expanded)
        for s in dels:
            live = full ^ s
            root = (live & -live).bit_length()-1
            for reverse,adj in ((False,rows),(True,cols)):
                reached = reach(adj,live,root)
                if reached != live:
                    expansion(reached,reverse)
                    expansion(live ^ reached,not reverse)
        if len(expanded) != old:
            continue
        cert = []
        for e in H:
            p,s,q = (sum(1<<i for i in V if side[i] in pos)
                     for side in shores[e])
            assert s.bit_count() == 2 and (p|s|q) == full
            assert not ((p&s)|(p&q)|(s&q))
            assert {(i,j) for i,j in arcs if (p>>i)&1 and (q>>j)&1} == {e}
            cert.append((e,p,s,q))
        # Verify again directly, without using SAT cut variables.
        for s in dels:
            live = full ^ s
            root = next(bits(live))
            assert reach(rows,live,root) == reach(cols,live,root) == live
        for i,j in arcs:
            rows[i] ^= 1<<j
            assert any(not (reach(rows,full^s,i) & (1<<j))
                       for s in dels if not (s & ((1<<i)|(1<<j))))
            rows[i] ^= 1<<j
        print("FOUND",a,b,"n",n,"X",sorted(X),"rows",rows,
              "deletion sets",len(dels),"critical arcs",len(arcs),
              "private cuts (edge,Pmask,Smask,Qmask)",cert,flush=True)
        return
    print("EXHAUSTED",a,b,"n",n,"rejected models",tested,
          "neighborhood constraints",len(expanded),flush=True)

def batch(profiles, seconds, **kw):
    ctx = get_context("fork")
    for a,b in profiles:
        start = monotonic()
        p = ctx.Process(target=search,args=(a,b),kwargs=kw)
        p.start()
        p.join(seconds)
        if p.is_alive():
            p.terminate()
            p.join()
            print("TIMEOUT",a,b,flush=True)
        elif p.exitcode:
            print("ERROR",a,b,p.exitcode,flush=True)
        print("elapsed",a,b,round(monotonic()-start,2),flush=True)
''')
import sys
sys.path.insert(0, str(work))
from experiment import batch
print("Reusable module:", module, flush=True)
batch([(a,b) for t in range(2,7) for a in range(4)
       for b in range(a,4) if a+b == t], 34)
```
