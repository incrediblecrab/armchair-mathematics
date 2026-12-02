```python
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

N = 1024
M = N - 1
FULL = (1 << N) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def shift_back(m, t):
    return (m >> t) | ((m << (N - t)) & FULL)

def inspect(A, cell=None, cap=512):
    count, cuts = 0, set()
    for t in bits(A):
        L = A & shift_back(A, t)
        for x in bits(L):
            Y = L & shift_back(L, x)
            count += Y.bit_count()
            if Y and cell is not None:
                for y in ((Y & -Y).bit_length() - 1, Y.bit_length() - 1):
                    edge = 0
                    for v in (t, x, y, t+x, t+y, x+y, t+x+y):
                        edge |= 1 << cell[v & M]
                    cuts.add(edge)
                if len(cuts) >= cap:
                    return None, cuts
    return count, cuts

control = sum(1 << x for x in range(N) if x % 8 in (1, 3, 4, 5, 7))
print("control: size, exact ordered cubes =", control.bit_count(), inspect(control)[0],
      flush=True)

def experiment(q):
    start = monotonic()
    cell = [8 * (q*x // N) + x % 8 for x in range(N)]
    buckets = [[] for _ in range(8*q)]
    for x, c in enumerate(cell):
        buckets[c].append(x)
    w = list(map(len, buckets))
    K = 5*q
    heavy = [i+1 for i, wi in enumerate(w) if wi == max(w)]
    need = 641 - K*min(w)
    assert max(w) == min(w)+1
    print("q =", q, "weight histogram =", dict(Counter(w)),
          "required heavy cells =", need, flush=True)

    b = [1 << c for c in cell]
    raw = set()
    # All actual triples (x,x,y), including x=y.
    for x in range(N):
        xx = (2*x) & M
        base = b[x] | b[xx]
        for y in range(N):
            raw.add(base | b[y] | b[(x+y)&M] | b[(xx+y)&M])

    def seed(reps, maxlen):
        for i, x in enumerate(reps):
            for j in range(i, len(reps)):
                y = reps[j]
                xy = x+y
                base = b[x] | b[y] | b[xy&M]
                for z in reps[j:]:
                    edge = base | b[z] | b[(x+z)&M] | b[(y+z)&M] | b[(xy+z)&M]
                    if edge.bit_count() <= maxlen:
                        raw.add(edge)

    seed([v[0] for v in buckets], 7)
    seed([x for v in buckets for x in (v[0], v[len(v)//2], v[-1])], 5)

    def minimal(edge):
        sub = (edge-1) & edge
        while sub:
            if sub in raw:
                return False
            sub = (sub-1) & edge
        return True

    edges = sorted(e for e in raw if minimal(e))
    print("q =", q, "minimal seed cuts by arity =",
          dict(sorted(Counter(e.bit_count() for e in edges).items())), flush=True)
    del raw
    pool = IDPool(start_from=8*q+1)
    ids = list(range(1, 8*q+1))
    with Glucose4() as sat:
        for enc in (CardEnc.equals(ids, K, vpool=pool, encoding=EncType.totalizer),
                    CardEnc.atleast(heavy, need, vpool=pool, encoding=EncType.totalizer)):
            sat.append_formula(enc.clauses)
        for e in edges:
            sat.add_clause([-1-i for i in bits(e)])
        models = newcuts = 0
        timer = Timer(max(0.1, 125 - (monotonic()-start)), sat.interrupt)
        timer.start()
        try:
            while monotonic()-start < 125:
                ans = sat.solve_limited(expect_interrupt=True)
                if ans is False:
                    print("q =", q, "UNSAT; models inspected =", models,
                          "additional actual-cube cuts =", newcuts, flush=True)
                    return
                if ans is None:
                    break
                chosen = {v-1 for v in sat.get_model() if 1 <= v <= 8*q}
                A = sum(1 << x for x in range(N) if cell[x] in chosen)
                assert len(chosen) == K and A.bit_count() >= 641
                models += 1
                count, cuts = inspect(A, cell)
                if not cuts:
                    assert count == 0
                    print("WITNESS q =", q, "cell IDs (8*sector + residue) =",
                          sorted(chosen), "size =", A.bit_count(),
                          "exact ordered cubes =", count, flush=True)
                    return
                for e in sorted(cuts):
                    sat.add_clause([-1-i for i in bits(e)])
                newcuts += len(cuts)
        finally:
            timer.cancel()
            timer.join()
        print("q =", q, "TIMEOUT; models inspected =", models,
              "additional actual-cube cuts =", newcuts, flush=True)

for q in (7, 11):
    experiment(q)
```
