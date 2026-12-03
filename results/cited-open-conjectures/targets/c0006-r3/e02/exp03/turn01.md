```python
from itertools import combinations
from math import comb
from time import monotonic
from threading import Timer
import numpy as np
from pysat.solvers import Glucose4

n = 25
V = range(n)
edges = list(combinations(V, 2))
idx = np.zeros((n, n), dtype=np.int16)
for t, (i, j) in enumerate(edges, 1):
    idx[i, j] = idx[j, i] = t

def clauses(k, order):
    T = np.array(list(combinations(V, k)), dtype=np.int16)
    return np.column_stack([idx[T[:, p], T[:, q]]
                            for p, q in zip(order, order[1:])])

# Variables mean blue. Each row lists exactly the required edges of one copy.
C = clauses(7, [0, 1, 2, 3, 4, 5, 6, 0])
P = clauses(5, [0, 4, 1, 3, 2])
assert (len(C), len(P)) == (comb(n, 7), comb(n, 5))

def check(N, blue):
    rc = sum(all(not blue(i, j) for i, j in zip(t, t[1:] + t[:1]))
             for t in combinations(range(N), 7))
    bp = sum(blue(a, e) and blue(b, e) and blue(b, d) and blue(c, d)
             for a, b, c, d, e in combinations(range(N), 5))
    F = set()
    detected = False
    for e in range(N):
        S = [v for v in range(e) if blue(v, e)]
        detected |= bool(F.intersection(S[1:]))
        F.update(S[:-1])
    assert detected == bool(bp)
    return rc, bp

print("24, six K4:", check(24, lambda i, j: i//4 == j//4), flush=True)
baseline = np.array([False] + [j-i <= 3 for i, j in edges])
print("25, blue spans <=3:", check(25, lambda i,j: abs(i-j) <= 3), flush=True)

def add_projected(s, A, positive, free):
    for start in range(0, len(A), 20000):
        rows = A[start:start+20000]
        fixed_satisfies = (~free[rows]) & (baseline[rows] == positive)
        rows = rows[~fixed_satisfies.any(axis=1)]
        for row in np.where(free[rows], rows if positive else -rows, 0).tolist():
            s.add_clause([x for x in row if x])

def attempt(w, seconds):
    # This restriction is only a way of seeking a witness. At w=13 all edges are free.
    E = set(range(w)) | set(range(n-w, n))
    free = np.array([False] + [i in E and j in E for i,j in edges])
    with Glucose4() as s:
        for i in np.flatnonzero(~free)[1:]:
            s.add_clause([int(i) if baseline[i] else -int(i)])
        add_projected(s, C, True, free)
        add_projected(s, P, False, free)
        s.set_phases([i if baseline[i] else -i for i in range(1,len(edges)+1)])
        timer = Timer(seconds, s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("end width", w, "free edges", int(free.sum()), "result", ans,
              "conflicts", s.accum_stats()["conflicts"], flush=True)
        if ans is True:
            B = set(x for x in s.get_model() if x > 0)
            blue = lambda i,j: int(idx[i,j]) in B
            counts = check(n, blue)
            assert counts == (0, 0)
            print("25 verified (red MC7, blue AP5):", counts,
                  "tuple totals:", len(C), len(P))
            print("1-based exceptions to blue iff span <=3:",
                  [(i+1,j+1) for i,j in edges if blue(i,j) != (j-i <= 3)])
            print("lex bits, 1=blue:", ''.join(str(int(blue(i,j))) for i,j in edges))
            return True
    return False

deadline = monotonic() + 255
for w, budget in [(3,2),(4,3),(5,5),(6,8),(7,12),(9,20),(11,30),(13,160)]:
    left = deadline - monotonic()
    if left < 8 or attempt(w, min(budget, left-5)):
        break
```
