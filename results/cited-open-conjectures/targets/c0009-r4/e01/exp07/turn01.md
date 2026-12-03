```python
from functools import lru_cache
from threading import Timer
from time import monotonic

import numpy as np
from pysat.solvers import Glucose4

def search(b, d, cap, seconds):
    t = (2*b-1)*d - 1
    shift = (b-3)*d
    blocks = (0, 1, b-2, b-1)
    n = 4*t
    nv = 0

    def var():
        nonlocal nv
        nv += 1
        return nv

    def neg(p):
        return not p if type(p) is bool else -p

    with Glucose4() as sat:
        def clause(*lits):
            if not any(p is True for p in lits):
                sat.add_clause([p for p in lits if p is not False])

        # l[x][k] means L_x > k; v[z][k] means U_z < k.
        l, v, c = ([[var() for _ in range(t)] for _ in range(t)]
                   for _ in range(3))
        for x in range(t):
            for k in range(t-1):
                clause(-l[x][k+1], l[x][k])
                clause(-v[x][k], v[x][k+1])
            for z in range(t):
                for k in range(t-shift):
                    clause(l[x][k], v[z][k+shift], c[x][z])
                for k in range(t+1):
                    clause(-c[x][z], -l[x][k-1] if k else False,
                           -v[z][k+shift] if k+shift < t else False)

        def red(i, j):
            I, x = divmod(i, t)
            J, z = divmod(j, t)
            p, q = blocks[I], blocks[J]
            if p == q: return True
            if (p, q) == (0, 1): return l[x][z]
            if (p, q) == (b-2, b-1): return v[z][x]
            if (p, q) == (0, b-1): return c[x][z]
            return False

        # A forced-true state means a red path of m vertices exists
        # inside [i,j], starting at i (s=0) or j (s=1).
        @lru_cache(None)
        def state(s, i, j, m):
            if m > cap or m > j-i+1: return False
            if m <= (t-i%t if s == 0 else j%t+1): return True
            return var()

        for width in range(1, n):
            for i in range(n-width):
                j = i+width
                r = red(i, j)
                for m in range(2, min(cap+1, width+1)+1):
                    for s in (0, 1):
                        dest = state(s, i, j, m)
                        if dest is True: continue
                        clause(neg(state(s, i+s, j-1+s, m)), dest)
                        clause(neg(r), neg(state(1-s, i+1-s, j-s, m-1)), dest)

        timer = Timer(seconds, sat.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is not True:
            return ("UNSAT" if ans is False else "TIMEOUT"), None
        pos = set(p for p in sat.get_model() if p > 0)
        return "SAT", ([sum(p in pos for p in row) for row in l],
                       [t-1-sum(p in pos for p in row) for row in v])

def certificate(b, d, L, U):
    t, a = len(L), 2*b*d
    n = b*t
    def red(i, j):
        p, x = divmod(i, t)
        q, y = divmod(j, t)
        if p == q: return True
        if (p, q) == (0, b-1): return U[y]-L[x] >= (b-3)*d
        if q != p+1: return False
        if p == 0: return y < L[x]
        if q == b-1: return x > U[y]
        return y-x < d

    # Count on all b blocks, independently of the SAT encoding.
    B = np.zeros((n, n), dtype=object)
    for i in range(n):
        for j in range(i+1, n):
            B[i,j] = int(not red(i,j))
    cycles = int((np.linalg.matrix_power(B, b-1)*B).sum())

    F = [[1]*n for _ in range(n)]
    G = [[1]*n for _ in range(n)]
    maxima, target = [1, 1], (0, 0)
    for m in range(2, n+1):
        H = [[0]*n for _ in range(n)]
        K = [[0]*n for _ in range(n)]
        for w in range(m-1, n):
            for i in range(n-w):
                j = i+w
                r = red(i,j)
                H[i][j] = H[i][j-1] + r*G[i+1][j]
                K[i][j] = K[i+1][j] + r*F[i][j-1]
        counts = sum(row[-1] for row in H), sum(K[0])
        if m == a: target = counts
        for s in (0, 1):
            if counts[s]: maxima[s] = m
        if not any(counts): break
        F, G = H, K
    return maxima, target, cycles

start = monotonic()
for b, d, allowance in [(5, 1, 120), (6, 1, 65), (7, 1, 45), (5, 2, 30)]:
    a = 2*b*d
    for cap in (a-1, a):
        remaining = int(275 - (monotonic()-start))
        if remaining < 4: break
        status, pair = search(b, d, cap, min(allowance if cap < a else 15, remaining))
        print(f"b={b} d={d} red_cap={cap}: {status}", flush=True)
        if pair is not None:
            cert = certificate(b, d, *pair)
            print("L,U =", pair, "red maxima, red target counts, blue cycle count =", cert,
                  flush=True)
            assert max(cert[0]) <= cap and cert[2] == 0
            if max(cert[0]) < a:
                print("COUNTEREXAMPLE", (a,b), "n =", b*len(pair[0]), flush=True)
                break
        if status == "TIMEOUT": break
    else:
        continue
    if pair is not None and max(cert[0]) < a: break
```
