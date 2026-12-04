```python
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

N = 30
seed = [0,1,1,5,13,28,32,96,224,448,512,1536,3584,7168,8192,24576,
        57344,114688,131072,393216,917504,1835008,2097152,6291456,
        14680064,29360128,3,67108867,234881026]

# Symbolically generate all 29 columns and the extension column together.
# B[i,j] is positive for blue. M[b,j] describes marks BEFORE column j.
nv = 0
def var():
    global nv
    nv += 1
    return nv
B = {(i,j): var() for j in range(N) for i in range(j)}
M = {(b,j): var() for j in range(1,N) for b in range(j)}
cnf = []
add = cnf.append
for j in range(1,N):
    for b in range(j):
        if j+1 < N:
            add([-M[b,j], M[b,j+1]])
        for a in range(b):
            add([-M[b,j], -B[a,j], -B[b,j]])
        if j+1 < N:
            for c in range(b+1,j):
                add([-B[b,j], -B[c,j], M[b,j+1]])

# P[i,j,t]: an increasing red path on exactly t vertices from i to j.
# Length 2 is the negated edge literal. Only forward implications are
# needed: for any valid colouring the actual marks and paths give a model.
P = {(i,j,2): -B[i,j] for i,j in B}
for t in range(3,8):
    for j in range(t-1, N-(8-t)):
        for i in range(j-t+2):
            z = P[i,j,t] = var()
            for h in range(i+t-2,j):
                add([-P[i,h,t-1], B[h,j], z])
for (i,h,t), z in P.items():
    if t == 7:
        for j in range(h+1,N):
            add([-z, B[i,j], B[h,j]])

# Redundant short-span clauses expose actual forbidden copies to propagation
# without waiting for a choice of auxiliary literals.
for e in range(N):
    for a,b,c,d in combinations(range(max(0,e-9),e),4):
        add([-B[a,e],-B[b,e],-B[b,d],-B[c,d]])
    for q in combinations(range(max(0,e-11),e),7):
        add([B[q[0],e], B[q[-1],e]] +
            [B[i,j] for i,j in zip(q,q[1:])])

def verify(model):
    pos = set(x for x in model if x > 0)
    cols = [sum(1 << i for i in range(j) if B[i,j] in pos) for j in range(N)]
    A = [[bool(s >> i & 1) for i in range(N)] for s in cols]
    ap = sum(A[e][a] and A[e][b] and A[d][b] and A[d][c]
             for a,b,c,d,e in combinations(range(N),5))
    mc = sum(not (A[b][a] or A[c][b] or A[d][c] or A[e][d] or
                  A[f][e] or A[g][f] or A[h][g] or A[h][a])
             for a,b,c,d,e,f,g,h in combinations(range(N),8))
    print("N=30 blue masks:", *cols, flush=True)
    print("direct counts red MC8, blue AP5:", mc, ap,
          "subsets tested:", comb(N,8), comb(N,5), flush=True)
    assert mc == ap == 0

def assumptions(prefix):
    return [v if seed[j] >> i & 1 else -v
            for (i,j),v in B.items() if j < prefix]

print("variables, clauses:", nv, len(cnf), flush=True)
deadline = monotonic() + 247
with Glucose4(bootstrap_with=cnf) as g:
    g.set_phases(assumptions(29) +
                 [B[i,29] if i in (0,1,26,27,28) else -B[i,29] for i in range(29)])
    for n in [24,22,20,18,16,14,12,10,8,6,4,2,0]:
        left = deadline - monotonic()
        if left <= 0:
            break
        budget = min(left, 9 if n >= 12 else 13 if n else left)
        timer = Timer(budget, g.interrupt)
        timer.start()
        try:
            ans = g.solve_limited(assumptions=assumptions(n), expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            g.clear_interrupt()
        print("fixed seed columns:", n, "completion at 30:", ans,
              "cumulative conflicts:", g.accum_stats()["conflicts"], flush=True)
        if ans:
            verify(g.get_model())
            break
        if ans is False:
            core = g.get_core() or []
            print("UNSAT core (signed edge IDs, ID=1+j*(j-1)//2+i for i<j zero-based):",
                  *sorted(core,key=abs), flush=True)
            if not core:
                print("Unrestricted exclusion at 30; 29 seed verified in turn 1.")
                break
```
