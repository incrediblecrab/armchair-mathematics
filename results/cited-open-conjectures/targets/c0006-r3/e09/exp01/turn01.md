```python
from collections import Counter
from itertools import combinations
from multiprocessing import get_context
from threading import Timer
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

letters = "ABCDE"
edges = ("AB", "AC", "BE", "CD", "DE")
blue = {a: {a} for a in letters}
for a, b in edges:
    blue[a].add(b)
    blue[b].add(a)

def score(w):
    # At the start of row i, R[j] is the right-start score on [i+1,j].
    n = len(w)
    R = [1] * n
    best = 1
    for i in range(n - 1, -1, -1):
        L = 1
        for j in range(i + 1, n):
            if w[j] in blue[w[i]]:
                L, R[j] = max(L, 1 + R[j]), max(R[j], 1 + L)
        best = max(best, L)
    return best

def zig(s):
    return [s[h // 2] if h % 2 == 0 else s[-1 - h // 2]
            for h in range(len(s))]

def direct(w):
    for h in range(len(w), 0, -1):
        for s in combinations(range(len(w)), h):
            p = zig(s)
            if all(w[j] in blue[w[i]] for i, j in zip(p, p[1:])):
                return h

def opposite_ranks(t):
    # For each insertion gap, delete the outsider and record the 1-based
    # ranks of its one or two neighbours in the prescribed path.
    ans = []
    for gap in range(2*t + 1):
        s = list(range(1, 2*t + 1))
        s.insert(gap, 0)
        p = zig(s)
        k = p.index(0)
        ans.append(tuple(p[u] for u in (k-1, k+1) if 0 <= u < len(p)))
    return ans

def passes(w, ranks):
    for a, b in edges:
        projection = [c for c in w if c == a or c == b]
        gap = 0
        for c in w:
            if c == a or c == b:
                gap += 1
            elif all(projection[r-1] in blue[c] for r in ranks[gap]):
                return False
    return True

def insertions():
    rows, moves, hits = [], [], []
    for t in range(2, 25):
        seed = "AB"*t + "E"*t + "D" + "DC"*(t-1)
        assert Counter(seed) == Counter({a: t - (a == "C") for a in letters})
        ranks = opposite_ranks(t)
        words = [seed[:i] + "C" + seed[i:] for i in range(len(seed)+1)]
        h = Counter(score(w) for w in words)
        fc = sum(passes(w, ranks) for w in words)
        rows.append((t, score(seed), sorted(h.items()), fc))
        if min(h) <= 2*t:
            hits.append((t, next(w for w in words if score(w) <= 2*t)))
        if t <= 6:
            relocated = set()
            for w in set(words):
                for i, a in enumerate(w):
                    v = w[:i] + w[i+1:]
                    relocated.update(v[:j] + a + v[j:] for j in range(len(v)+1))
            surviving = sorted(w for w in relocated if passes(w, ranks))
            scores = Counter(score(w) for w in surviving)
            moves.append((t, len(relocated), len(surviving), sorted(scores.items())))
            hits.extend((t, w) for w in surviving if score(w) <= 2*t)
        if t == 2:
            assert all(score(w) == direct(w) for w in set(words))
    return ("insertions: (t, seed maximum, maximum:gap-count, filter passes)", rows,
            "one arbitrary relocation: (t, distinct, filter passes, survivor maxima)", moves,
            "verified hits", [(t,w,score(w)) for t,w in hits[:10]])

def sat(t):
    n, q = 5*t, 2*t
    pool = IDPool(start_from=2)
    new = pool.id
    cnf = [[1]]
    def add(*cl):
        if 1 not in cl:
            cnf.append([x for x in cl if x != -1])
    X = [{a: new() for a in letters} for _ in range(n)]
    for row in X:
        add(*row.values())
        for u, v in combinations(row.values(), 2):
            add(-u, -v)
    for a in letters:
        cnf.extend(CardEnc.atmost([row[a] for row in X], bound=t,
                                 vpool=pool, encoding=EncType.seqcounter).clauses)
    # Type-cycle automorphisms only; never reverse the vertex order.
    add(X[0]["A"])
    for i in range(n):
        add(-X[i]["C"], *(X[j]["B"] for j in range(i)))
    ranks = opposite_ranks(t)
    for a, b in edges:
        Z = [None] + [new() for _ in range(q)]  # True iff rank r has type a.
        prev = [1] + [-1]*(q+1)
        for i in range(n):
            xa, xb = X[i][a], X[i][b]
            member = new()
            add(-xa, member)
            add(-xb, member)
            add(-member, xa, xb)
            for g in range(min(q,i)+1):
                guard = (-prev[g], prev[g+1])
                if g < q:
                    add(*guard, -xa, Z[g+1])
                    add(*guard, -xb, -Z[g+1])
                for c in letters:
                    if c in (a,b) or not (blue[c] & {a,b}):
                        continue
                    assert len(blue[c] & {a,b}) == 1
                    bad = [-Z[r] if a in blue[c] else Z[r] for r in ranks[g]]
                    add(*guard, -X[i][c], *bad)
            curr = [1] + [-1]*(q+1)
            for r in range(1, min(i+1,q)+1):
                z, u, v = new(), prev[r], prev[r-1]
                curr[r] = z
                # z <=> u OR (v AND member)
                add(-u,z)
                add(-v,-member,z)
                add(-z,u,v)
                add(-z,u,member)
            prev = curr

    def timed(s, seconds):
        timer = Timer(seconds, s.interrupt)
        timer.start()
        try:
            return s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()

    def modelword(s):
        m = set(s.get_model())
        return "".join(next(a for a in letters if row[a] in m) for row in X)

    nfilter = len(cnf)
    with Solver(name="g4", bootstrap_with=cnf) as s:
        v = timed(s, 12)
        first = None
        if v is False:
            return ("SAT", t, "clique filter UNSAT", nfilter)
        if v is True:
            w = modelword(s)
            assert passes(w, ranks) and all(w.count(a) == t for a in letters)
            first = (w, score(w))
            if first[1] <= q:
                return ("VERIFIED HIT", t, first)
        cnf.clear()
        B = {}
        for i, j in combinations(range(n), 2):
            z = B[i,j] = new()
            for a in letters:
                add(-X[i][a], z, *(X[j][c] for c in letters if c not in blue[a]))
                add(-X[i][a], -z, *(X[j][c] for c in letters if c in blue[a]))
        # Odd h starts at the left endpoint; even h at the right endpoint.
        # Only these parities can contribute to a left-start path of length q+1.
        F = {}
        for h in range(2, q+1):
            for i in range(n-h+1):
                for j in range(i+h-1, n):
                    z = F[h,i,j] = new()
                    skip = (h,i,j-1) if h % 2 else (h,i+1,j)
                    inner = (h-1,i+1,j) if h % 2 else (h-1,i,j-1)
                    if skip in F:
                        add(-F[skip],z)
                    add(-B[i,j], -(1 if h == 2 else F[inner]), z)
        for i in range(n-q):
            for j in range(i+q,n):
                add(-B[i,j], -F[q,i+1,j])
        s.append_formula(cnf)
        v = timed(s, 35)
        if v is True:
            w = modelword(s)
            h = score(w)
            assert passes(w,ranks) and h == q and all(w.count(a) == t for a in letters)
            return ("VERIFIED HIT", t, w, h)
        return ("SAT", t, "full UNSAT" if v is False else "full UNKNOWN",
                "first filter model and exact maximum", first,
                "clauses filter/full", nfilter, nfilter+len(cnf))

def job(t):
    return insertions() if t == 0 else sat(t)

if __name__ == "__main__":
    with get_context("fork").Pool(2) as workers:
        for result in workers.imap_unordered(job, [0,1,2,3,4,5,6,7,8]):
            print(result, flush=True)
```
