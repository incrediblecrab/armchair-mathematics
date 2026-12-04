```python
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver
import numpy as np
import sympy as sp

# Search beyond dimension four: fix a rejecting packing witness at zero.
# Blocks may be made inclusion-minimal; every such block has size <= s.
def spectral_search(n, blocks, local, seconds=45):
    start = monotonic()
    N, m = 1 << n, len(blocks)
    V = range(N)
    nb = [{x ^ (1 << i) for i in range(n)} for x in V]
    zone = set.union(*(nb[b] for b in blocks)) if local else set(V)
    def lit(x, val):
        return x+1 if val else -(x+1)
    group = []
    for p in permutations(range(n)):
        g = [sum(1 << p[i] for i in range(n) if x >> i & 1) for x in V]
        if {g[b] for b in blocks} == set(blocks):
            group.append(g)

    # Sylvester criterion by fraction-free elimination, with Python integers.
    # Returns true iff the tested squared norm is STRICTLY less than m.
    def small(A):
        K = (m*np.eye(len(A), dtype=int) - A @ A.T).tolist()
        prev = 1
        for i in range(len(K)):
            d = K[i][i]
            if d <= 0:
                return False
            for j in range(i+1, len(K)):
                for k in range(i+1, len(K)):
                    K[j][k] = (K[j][k]*d - K[j][i]*K[i][k]) // prev
            prev = d
        return True

    with Solver(name='g4') as sat:
        for b in blocks:
            sat.add_clause([lit(b,1)])
            t = (b-1) & b
            while True:
                sat.add_clause([lit(t,0)])
                if t == 0: break
                t = (t-1) & b
        for x in V:
            for T in combinations(nb[x], m):
                for a in (0,1):
                    sat.add_clause([lit(x,1-a)] + [lit(t,a) for t in T])

        it = 0
        while monotonic()-start < seconds:
            if not sat.solve():
                return ("exhausted", it)
            it += 1
            ones = {v-1 for v in sat.get_model() if v > 0}
            R, C = sorted(zone-ones), sorted(ones)
            A = np.array([[int(y in nb[x]) for y in C] for x in R], dtype=int)
            assert R and C
            if small(A):
                M = sp.Matrix(A @ A.T)
                w = (m*sp.eye(len(R))-M).inv()*sp.ones(len(R),1)
                assert all(t>0 for t in w) and (m*sp.eye(len(R))-M)*w == sp.ones(len(R),1)
                return ("obstruction", it, hex(sum(1<<x for x in ones)), R, list(w))
            # Remove vertices while retaining a rigorously certified norm >= sqrt(m).
            # Freezing the surviving labels forces this same submatrix in future models.
            r, c = list(range(len(R))), list(range(len(C)))
            for i in r.copy():
                trial = [j for j in r if j!=i]
                if not small(A[np.ix_(trial,c)]): r = trial
            for i in c.copy():
                trial = [j for j in c if j!=i]
                if not small(A[np.ix_(r,trial)]): c = trial
            assert not small(A[np.ix_(r,c)])
            for g in group:
                sat.add_clause([lit(g[R[i]],1) for i in r] + [lit(g[C[j]],0) for j in c])
        return ("timeout", it)

for blocks in [(1,2,12), (1,6,24), (1,2,4,24)]:
    result = spectral_search(5, blocks, True)
    print("n=5 blocks", blocks, "endpoint-local:", result, flush=True)
    if result[0]=="obstruction":
        print("unrestricted:", spectral_search(5, blocks, False), flush=True)
```
