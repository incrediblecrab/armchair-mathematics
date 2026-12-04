```python
from itertools import combinations
from hashlib import sha256
from multiprocessing import get_context
from time import monotonic
import pysat
from pysat.solvers import Cadical195

# Fresh, assumption-free replay. No seed, learned clauses, or cores from
# the first solver are used. Request CaDiCaL's internal proof checking.
def replay():
    n = 30
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv

    B = {(i,j): var() for j in range(n) for i in range(j)}
    M = {(i,j): var() for j in range(n) for i in range(j)}
    clauses = []
    add = clauses.append
    for j in range(n):
        for i in range(j):
            if j+1 < n:
                add([-M[i,j], M[i,j+1]])
            for a in range(i):
                add([-M[i,j], -B[a,j], -B[i,j]])
            if j+1 < n:
                for c in range(i+1,j):
                    add([-B[i,j], -B[c,j], M[i,j+1]])

    # Compose two increasing red paths at a common vertex. At length 8,
    # demand a blue closing edge instead of creating another path variable.
    P = {(i,j,2): -b for (i,j),b in B.items()}
    for t in range(3,9):
        for j in range(t-1,n):
            for i in range(j-t+2):
                out = B[i,j] if t == 8 else var()
                if t != 8:
                    P[i,j,t] = out
                for u in range(2,t):
                    v = t+1-u
                    for h in range(i+u-1,j-v+2):
                        add([-P[i,h,u], -P[h,j,v], out])

    # These redundant clauses are copied directly from the ordered patterns.
    for j in range(n):
        for a,b,c,d in combinations(range(max(0,j-9),j),4):
            add([-B[a,j],-B[b,j],-B[b,d],-B[c,d]])
        for q in combinations(range(max(0,j-11),j),7):
            add([B[q[0],j], B[q[-1],j]] +
                [B[a,b] for a,b in zip(q,q[1:])])

    digest = sha256()
    for c in clauses:
        digest.update((" ".join(map(str,c))+" 0\n").encode("ascii"))
    print("python-sat", pysat.__version__, "variables", nv, "clauses", len(clauses),
          "SHA256(clause lines only)", digest.hexdigest(), flush=True)
    with Cadical195() as g:
        g.configure({"check":1, "checkproof":3})
        g.append_formula(clauses)
        t0 = monotonic()
        ans = g.solve()
        print("unrestricted N=30:", "SAT" if ans else "UNSAT",
              "seconds", round(monotonic()-t0,2), "stats", g.accum_stats(), flush=True)
        if ans:
            pos = {x for x in g.get_model() if x>0}
            A = [[i<j and B[i,j] in pos for i in range(n)] for j in range(n)]
            mc = sum(not any(A[b][a] for a,b in zip(q,q[1:])) and not A[q[-1]][q[0]]
                     for q in combinations(range(n),8))
            ap = sum(A[e][a] and A[e][b] and A[d][b] and A[d][c]
                     for a,b,c,d,e in combinations(range(n),5))
            print("masks:", *[sum(1<<i for i in range(j) if A[j][i]) for j in range(n)])
            print("direct counts red MC8, blue AP5:", mc, ap, flush=True)
            assert mc == ap == 0

if __name__ == "__main__":
    p = get_context("fork").Process(target=replay)
    p.start()
    p.join(275)
    if p.is_alive():
        p.terminate()
        p.join()
        print("Independent proof-checking replay timed out; no conclusion from this run.")
    else:
        print("Independent replay exit:", p.exitcode)
```
