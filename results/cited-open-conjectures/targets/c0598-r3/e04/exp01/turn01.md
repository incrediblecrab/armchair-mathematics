```python
from itertools import combinations
from collections import Counter
from time import monotonic
import base64, zlib
import numpy as np
from pysat.solvers import Glucose4

n = 22
V = range(n)
R = range(5, n)
ALL = (1 << n) - 1
EXT = ALL ^ 31
D = [(i, (i + 2) % 5) for i in range(5)]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def flood(A, start, allowed):
    seen = 1 << start
    todo = seen
    while todo:
        b = todo & -todo
        todo ^= b
        add = A[b.bit_length() - 1] & allowed & ~seen
        todo |= add
        seen |= add
    return seen

def paths(A, limit=None):
    counts = [0] * 7
    bad = []
    def visit(p, allowed):
        k, v = len(p), p[-1]
        if k == 1 or p[0] < v:
            counts[k] += 1
            if k == 6:
                bad.append(p)
        if k < 6:
            nxt = allowed & ~(A[v] | (1 << v))
            for w in bits(A[v] & allowed):
                visit(p + (w,), nxt)
                if limit and len(bad) >= limit:
                    return
    for v in V:
        visit((v,), ALL ^ (1 << v))
        if limit and len(bad) >= limit:
            break
    return counts[1:], bad

def guard(A, X):
    N = [a | (1 << i) for i, a in enumerate(A)]
    safe = [X & ~(N[i] | N[j]) for i, j in D]
    U = [X & ~a for a in N]
    while True:
        reply = []
        for u in U:
            t = X
            for d in safe:
                m = 0
                for s in bits(u & d):
                    m |= N[s]
                t &= m
            reply.append(t)
        new = U.copy()
        for x in V:
            for y in bits(N[x]):
                new[x] &= reply[y]
        if new == U:
            return U
        U = new

def mobile(A):
    N = np.array([a | (1 << i) for i, a in enumerate(A)], dtype=np.uint32)
    T = ALL ^ (N[:, None, None] | N[None, :, None] | N[None, None, :])
    lut = np.zeros((3, 256), dtype=np.uint32)
    for h in range(3):
        for m in range(1, 256):
            b = m & -m
            j = 8*h + b.bit_length() - 1
            lut[h, m] = lut[h, m ^ b] | (int(N[j]) if j < n else 0)
    rounds = 0
    while True:
        B = lut[0, T & 255] | lut[1, (T >> 8) & 255] | lut[2, T >> 16]
        for axis in range(3):
            old = B.swapaxes(0, axis)
            new = np.empty_like(old)
            for x in V:
                new[x] = np.bitwise_and.reduce(old[list(bits(int(N[x])))], axis=0)
            B = new.swapaxes(0, axis)
        new = T & B
        if np.array_equal(new, T):
            break
        T = new
        rounds += 1
    rows = [int(T[i,j,k]) for i in V for j in range(i,n) for k in range(j,n)]
    return rows, rounds

def summarize(A, tag, verbose):
    cnt, bad = paths(A)
    assert not bad and flood(A, 0, ALL) == ALL
    X = flood(A, 5, EXT)
    U = guard(A, X)
    rows, rounds = mobile(A)
    covered = sum(bool(t) for t in rows)
    print(tag, "P1..P6", cnt, "|X|", X.bit_count(),
          "|U|", sum(t.bit_count() for t in U),
          "full trap states", sum(t.bit_count() for t in rows),
          "covered", (covered, len(rows)), "strict iterations", rounds, flush=True)
    if verbose or covered == len(rows):
        print("open adjacency masks", A, "U row masks", U, flush=True)
    if covered == len(rows):
        cert = b''.join(t.to_bytes(3, 'little') for t in rows)
        print("COUNTEREXAMPLE k=6; lexicographic i<=j<=k, 3-byte LE masks, zlib/base85:",
              base64.b85encode(zlib.compress(cert)).decode(), flush=True)
    return covered == len(rows)

# Positive control for the restricted trap: substitute the anchor C5 for
# Petersen vertex 01, double eight other vertices, leave the last single.
pairs = list(combinations(range(5), 2))
labels = [0]*5 + [j for j in range(1,9) for _ in range(2)] + [9]
control = [0]*n
for i,j in combinations(V,2):
    if (j < 5 and (j-i) in (1,4)) or not (set(pairs[labels[i]]) & set(pairs[labels[j]])):
        control[i] |= 1 << j
        control[j] |= 1 << i
assert not summarize(control, "control", True)

solver = Glucose4()
nv = 0
def var():
    global nv
    nv += 1
    return nv
cl = solver.add_clause
edges = list(combinations(V,2))
E = {p: var() for p in edges}
def e(i,j):
    return E[min(i,j), max(i,j)]
for i,j in combinations(range(5),2):
    cl([e(i,j) if j-i in (1,4) else -e(i,j)])

# Sort the otherwise interchangeable vertices 6..21 by their traces on
# 0..5. No edge among them is fixed, nor is the component X prescribed.
for a in range(6,n-1):
    for j in range(6):
        for prefix in range(1 << j):
            c = [e(j,a), -e(j,a+1)]
            for h in range(j):
                sign = -1 if prefix >> h & 1 else 1
                c.extend((sign*e(h,a), sign*e(h,a+1)))
            cl(c)

U = {(x,r):var() for x in V for r in R if x != r}
for (x,r), u in U.items():
    cl([-u, -e(x,r)])
# In a nonempty closed relation, following a third-cop walk to 0 and
# then passing with D={0,2} supplies such a state, up to relabelling.
cl([U[0,5]])
cl([-e(2,5)])

for y in V:
    active = {r:var() for r in R}
    for (x,r), u in U.items():
        cl([-u, active[r]] if x == y else [-u, -e(x,y), active[r]])
    for a,b in D:
        safe = {}
        for s in R:
            if s != y:
                q = safe[s] = var()
                for lit in (U[y,s], -e(a,s), -e(b,s)):
                    cl([-q,lit])
        for r in R:
            c = [-active[r]]
            for s,q in safe.items():
                if s == r:
                    c.append(q)
                else:
                    w = var()
                    cl([-w,q])
                    cl([-w,e(r,s)])
                    c.append(w)
            cl(c)

def pathcut(p):
    return [(-1 if j == i+1 else 1)*e(p[i],p[j])
            for i,j in combinations(range(6),2) if max(p[i],p[j]) >= 5]

# All six-vertex path cuts using four anchor vertices.
for i in range(5):
    p = tuple((i+j)%5 for j in range(4))
    for a in R:
        for b in R:
            if a != b:
                for q in ((a,b)+p, (a,)+p+(b,), p+(a,b)):
                    cl(pathcut(q))

# Necessary in any connected graph; additional component cuts are lazy.
for v in R:
    cl([e(v,j) for j in V if j != v])

stats = Counter()
deadline = monotonic() + 175
answer = "time budget, not an exclusion"
while monotonic() < deadline:
    solver.conf_budget(600)
    ok = solver.solve_limited()
    if ok is None:
        stats["budget slices"] += 1
        continue
    if not ok:
        answer = "exhausted"
        break
    pos = set(v for v in solver.get_model() if v > 0)
    A = [0]*n
    for (i,j), v in E.items():
        if v in pos:
            A[i] |= 1 << j
            A[j] |= 1 << i
    stats["models"] += 1
    comp = flood(A,0,ALL)
    if comp != ALL:
        cl([e(i,j) for i in bits(comp) for j in bits(ALL ^ comp)])
        stats["disconnect cuts"] += 1
        continue
    _, bad = paths(A, 256)
    if bad:
        for p in bad:
            cl(pathcut(p))
        stats["P6 cuts"] += len(bad)
        continue
    stats["survivors"] += 1
    assert guard(A, flood(A,5,EXT))[0] >> 5 & 1
    if summarize(A, "SAT survivor "+str(stats["survivors"]), stats["survivors"] <= 2):
        answer = "certified counterexample"
        break
    # A dominating triple remains dominating if its witnessing edges
    # remain present. Otherwise block only this complete labelled graph.
    has_cut = False
    for C in combinations(V,3):
        m = 0
        for x in C:
            m |= A[x] | (1 << x)
        if m == ALL:
            cl([-e(s,next(x for x in C if A[s] >> x & 1)) for s in V if s not in C])
            stats["domination cuts"] += 1
            has_cut = True
    if not has_cut:
        cl([-v if v in pos else v for v in E.values()])
        stats["whole graph blocks"] += 1
print("order-22 search:", answer, dict(stats), "SAT conflicts", solver.accum_stats()["conflicts"])
solver.delete()
```
