```python
import time
from functools import lru_cache
from itertools import combinations
import numpy as np
from pysat.solvers import Solver

# Exhaust all relocations without enumerating the possible recolorings at 39:
# remove two old vertices, then search jointly over the positions and colors
# of two replacements X < Y. Deleting either replacement recovers a 39-core.
start = time.monotonic()
first_class = 0
C = (0, 2, 4, 6, 7, 32, 33, 35, 37, 39)
L = np.array([0, 6, 0, 6, 0, 6, 0, 0])
U = np.array([7, 7, 1, 7, 1, 7, 1, 7])
x = np.arange(8)
A, M, D = x[None, :] >= L[:, None], x[:, None] < x[None, :], x[:, None] <= U[None, :]
seed = np.zeros((40, 40), dtype=bool)
for p, q in combinations(range(5), 2):
    seed[8*p:8*p+8, 8*q:8*q+8] = (
        (A, M, M, D)[p] if q == p+1 else
        ~(A @ M @ M @ D) if (p, q) == (0, 4) else True)

def counts(B):
    n = len(B)
    @lru_cache(None)
    def red(i, j, k, low):
        if B[i, j]:
            return 0
        if k == 2:
            return 1
        if low:
            return sum(red(t, j, k-1, False) for t in range(i+1, j))
        return sum(red(i, t, k-1, True) for t in range(i+1, j))
    r = tuple(sum(red(i, j, 10, low) for i, j in combinations(range(n), 2))
              for low in (True, False))
    red.cache_clear()
    b = sum(1 for i, j, k, l, m in combinations(range(n), 5)
            if B[i, j] and B[j, k] and B[k, l] and B[l, m] and B[i, m])
    return r + (b,)

assert counts(seed) == (1, 1, 0)
assert not any(seed[i, j] for i, j in combinations(C, 2))
classes = {}
for d, e in combinations(range(40), 2):
    if d not in C and e not in C:
        continue
    idx = [i for i in range(40) if i not in (d, e)]
    B = seed[np.ix_(idx, idx)]
    key = min(B.tobytes(), B[::-1, ::-1].T.tobytes())
    if key not in classes:
        classes[key] = (B, [])
    classes[key][1].append((d, e))
print("38-core deletion pairs:", sum(len(v) for _, v in classes.values()),
      "classes up to equality and order reflection:", len(classes), flush=True)

def witnesses(B):
    n = len(B)
    I = np.arange(n)[:, None]
    J = I.T
    R = (I < J) & ~B
    f = g = R
    left, right = {}, {}
    for k in range(3, 11):
        left[k] = np.where(g, I, -1).max(axis=0)
        right[k] = np.where(f, J, n).min(axis=1)
        f = R & (I < left[k][None, :])
        g = R & (J > right[k][:, None])
    for low0, ends in ((True, f), (False, g)):
        for i, j in zip(*np.nonzero(ends)):
            low = low0
            walk = []
            for k in range(10, 2, -1):
                if low:
                    walk.append(int(i))
                    i = left[k][j]
                else:
                    walk.append(int(j))
                    j = right[k][i]
                low = not low
            walk.extend((int(i), int(j)) if low else (int(j), int(i)))
            yield walk, 1
    T = B.astype(np.int32)
    W = [None, T]
    for _ in range(3):
        W.append(W[-1] @ T)
    for i, j in zip(*np.nonzero(B & (W[4] > 0))):
        walk = [int(i)]
        for k in (3, 2, 1):
            walk.append(int(np.flatnonzero(B[walk[-1]] & (W[k][:, j] > 0))[0]))
        yield walk + [int(j), int(i)], -1

m = 38
stride = 2*m
def edge(s, i):
    return s*stride + i + 1
def ge(s, t):
    return s*stride + m + t  # gap of slot s is >= t, 1 <= t <= m
cross = 2*stride + 1

def install_order(sat, slots):
    sat.add_clause([cross, -cross])
    for s in range(slots):
        for t in range(1, m):
            sat.add_clause([-ge(s, t+1), ge(s, t)])
    if slots == 2:
        for t in range(1, m+1):
            sat.add_clause([-ge(0, t), ge(1, t)])

def materialize(core, model, slots):
    val = np.zeros(cross+1, dtype=bool)
    val[[v for v in model if v > 0]] = True
    gaps = [int(val[ge(s, 1):ge(s, m)+1].sum()) for s in range(slots)]
    assert gaps == sorted(gaps)
    pos = [g+s for s, g in enumerate(gaps)]
    fixed = [i for i in range(m+slots) if i not in pos]
    labels = [0]*(m+slots)
    B = np.zeros((m+slots, m+slots), dtype=bool)
    B[np.ix_(fixed, fixed)] = core
    for i, p in enumerate(fixed):
        labels[p] = i
    for s, p in enumerate(pos):
        labels[p] = m+s
        colors = val[edge(s, 0):edge(s, m-1)+1]
        B[fixed[:gaps[s]], p] = colors[:gaps[s]]
        B[p, fixed[gaps[s]:]] = colors[gaps[s]:]
    if slots == 2:
        B[pos[0], pos[1]] = val[cross]
    return B, labels, gaps, val

def cuts(B, labels, gaps, val):
    out = set()
    for walk, sign in witnesses(B):
        w = [labels[i] for i in walk]
        new = {i-m for i in w if i >= m}
        assert new
        old = [i for i in w if i < m]
        clause = []
        for u, v in zip(w, w[1:]):
            a, b = sorted((u, v))
            if a >= m:
                clause.append(sign*cross)
            elif b >= m:
                clause.append(sign*edge(b-m, a))
        # The same copy exists throughout this box of insertion gaps.
        for s in new:
            lo = max((i+1 for i in old if i < gaps[s]), default=0)
            hi = min((i for i in old if i >= gaps[s]), default=m)
            if lo:
                clause.append(-ge(s, lo))
            if hi < m:
                clause.append(ge(s, hi+1))
        c = tuple(sorted(set(clause)))
        assert all(bool(val[abs(v)]) != (v > 0) for v in c)
        out.add(c)
        if len(new) == 1:
            s = next(iter(new))
            delta = stride if s == 0 else -stride
            out.add(tuple(sorted((1 if v > 0 else -1)*(abs(v)+delta) for v in c)))
    return out

def solve_class(core):
    singles = set()
    feasible = []
    calls = 0
    with Solver(name="g3") as single:
        install_order(single, 1)
        for g in range(m+1):
            ass = ([ge(0, g)] if g else []) + ([-ge(0, g+1)] if g < m else [])
            while single.solve(assumptions=ass):
                if time.monotonic()-start > 268:
                    raise TimeoutError
                calls += 1
                B, lab, gaps, val = materialize(core, single.get_model(), 1)
                assert gaps == [g]
                cs = cuts(B, lab, gaps, val)
                if not cs:
                    feasible.append(g)
                    break
                for c in sorted(cs-singles):
                    if all(abs(v) <= stride for v in c):
                        single.add_clause(c)
                singles.update(cs)
            else:
                bad = tuple(-v for v in ass)
                singles.add(bad)
                singles.add(tuple((1 if v > 0 else -1)*(abs(v)+stride) for v in bad))
    with Solver(name="g3", bootstrap_with=sorted(singles)) as pair:
        install_order(pair, 2)
        while pair.solve():
            if time.monotonic()-start > 268:
                raise TimeoutError
            calls += 1
            B, lab, gaps, val = materialize(core, pair.get_model(), 2)
            cs = cuts(B, lab, gaps, val)
            if not cs:
                return B, gaps, feasible, calls
            for c in sorted(cs):
                pair.add_clause(c)
    return None, None, feasible, calls

def run():
    done = pairs = surviving = calls = 0
    for h, (core, sources) in enumerate(classes.values()):
        if h < first_class:
            continue
        try:
            result, gaps, feasible, k = solve_class(core)
        except TimeoutError:
            print("Time slice ended; next unproved class:", h, "representative:", sources[0],
                  "completed classes:", done, "covered deletion pairs:", pairs, flush=True)
            return
        calls += k
        if result is not None:
            cert = counts(result)
            masks = [sum(1 << int(j) for j in np.flatnonzero(row)) for row in result]
            print("CANDIDATE: original seed deletions", sources[0], "38-core gaps", gaps,
                  "counts", cert, "upper blue row masks, absolute bit j:", masks, flush=True)
            assert cert == (0, 0, 0)
            return
        done += 1
        pairs += len(sources)
        surviving += len(feasible)*(len(feasible)+1)//2
        if done == 1 or done % 10 == 0:
            print("through class", h, "UNSAT; covered deletion pairs", pairs,
                  "single-feasible gap pairs across representatives", surviving,
                  "candidate colorings checked", calls,
                  "seconds", round(time.monotonic()-start, 2), flush=True)
    print("EXHAUSTED from class", first_class, "classes:", done,
          "source deletion pairs:", pairs, "gap pairs per source:", 780,
          "single-feasible representative gap pairs:", surviving, "SAT models checked:", calls,
          "seconds", round(time.monotonic()-start, 2), flush=True)

run()
```
