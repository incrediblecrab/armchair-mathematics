```python
from itertools import combinations, combinations_with_replacement, islice
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

V = range(28)
edges = list(combinations(V, 2))
X = {e: k for k, e in enumerate(edges, 1)}
def x(u, v):
    return X[min(u, v), max(u, v)]

left = list(combinations(range(7, 12), 2))
right = [(27-v, 27-u) for u, v in left]
print("First-blue lists (zero-based):", list(enumerate(zip(left, right))), flush=True)

ends = (tuple(range(7)), tuple(range(21, 28)))
fixed_red = {X[e] for end in ends for e in combinations(end, 2)}
base = [[-v] for v in sorted(fixed_red)]
def add(clause):
    if not any(-lit in fixed_red for lit in clause):
        base.append([lit for lit in clause if lit not in fixed_red])

for a, b, c, d in combinations(V, 4):
    add([-x(a,b), -x(b,c), -x(c,d), -x(a,d)])
ncycles = len(base) - len(fixed_red)

# D[k,l,r,s]: a red alternating k-path in [l,r] starting at
# l for s=0 or r for s=1. Its second vertex need not be the opposite endpoint.
D = {}
nv = len(edges)
for k in range(2, 9):
    for l in V:
        for r in range(l+k-1, 28):
            for s in (0, 1):
                nv += 1
                D[k,l,r,s] = nv
for (k,l,r,s), h in D.items():
    inner = (l+1,r,1) if s == 0 else (l,r-1,0)
    shorter = (l,r-1,0) if s == 0 else (l+1,r,1)
    if r-l+1 > k:
        add([-D[(k,)+shorter], h])
    add([x(l,r), h] if k == 2 else [x(l,r), -D[(k-1,)+inner], h])
for l in V:
    for r in range(l+8, 28):
        add([x(l,r), -D[8,l+1,r,1]])
        add([x(l,r), -D[8,l,r-1,0]])
ninterval = len(base) - len(fixed_red) - ncycles

p = (0,8,1,7,2,6,3,5,4)
q = tuple(8-t for t in p)
for end in ends:
    for extra in combinations(sorted(set(V)-set(end)), 2):
        vs = sorted(end + extra)
        for order in (p, q):
            add([x(vs[a], vs[b]) for a,b in zip(order, order[1:])])
print("vars, red units, cycle, interval, direct clauses:",
      nv, len(fixed_red), ncycles, ninterval,
      len(base)-len(fixed_red)-ncycles-ninterval, flush=True)

def branch(i,j):
    return ([[-X[e]] for e in left[:i]] + [[X[left[i]]]] +
            [[-X[e]] for e in right[:j]] + [[X[right[j]]]])

def check_rup(cnf, proof, deadline):
    # Keeping deleted clauses is sound for RUP. No search calls in the checker.
    digest = sha256()
    n = 0
    with Minisat22(bootstrap_with=cnf) as checker:
        conflict = not checker.propagate()[0]
        for line in proof:
            if line.startswith("d"):
                continue
            fields = list(map(int, line.split()))
            if not fields or fields[-1] != 0:
                return "bad-format", n
            clause = fields[:-1]
            if not conflict and checker.propagate(assumptions=[-z for z in clause])[0]:
                return "non-RUP", n+1
            digest.update((" ".join(map(str, fields))+"\n").encode())
            n += 1
            if not clause:
                return "checked", (n, digest.hexdigest())
            if not conflict:
                conflict = not checker.add_clause(clause, no_return=False)
            if n % 512 == 0 and monotonic() >= deadline:
                return "check-timeout", n
        if conflict or not checker.propagate()[0]:
            digest.update(b"0\n")
            return "checked", (n+1, digest.hexdigest())
        return "missing-empty", n

def certify(model, i, j):
    import numpy as np
    positive = set(t for t in model if t > 0)
    blue = np.zeros((28,28), dtype=bool)
    for (a,b), t in X.items():
        blue[a,b] = blue[b,a] = t in positive
    print("Blue larger neighbors; all unlisted edges red:",
          {a:[b for b in range(a+1,28) if blue[a,b]] for a in V}, flush=True)
    assert not (fixed_red & positive)
    assert all((u[0] in positive) if u[0]>0 else (-u[0] not in positive)
               for u in branch(i,j))
    # Independent exhaustive counts on sorted subsets, without any SAT auxiliaries.
    f = r = seen9 = 0
    it = combinations(V, 9)
    while chunk := list(islice(it, 40000)):
        A = np.asarray(chunk, dtype=np.intp)
        seen9 += len(A)
        for sign, ranks in enumerate(((0,8,1,7,2,6,3,5,4), (8,0,7,1,6,2,5,3,4))):
            bad = ~blue[A[:,ranks[:-1]], A[:,ranks[1:]]].any(axis=1)
            if sign == 0:
                f += int(bad.sum())
            else:
                r += int(bad.sum())
    c = seen4 = 0
    for a,b,u,v in combinations(V,4):
        seen4 += 1
        c += int(blue[a,b] and blue[b,u] and blue[u,v] and blue[a,v])
    print("9-subsets, 4-subsets, (F,R,C):", seen9, seen4, (f,r,c), flush=True)
    assert (f,r,c) == (0,0,0)

pairs = sorted(combinations_with_replacement(range(10), 2),
               key=lambda z: (-sum(z), z))
start = monotonic()
results = {}
for k, (i,j) in enumerate(pairs):
    cnf = base + branch(i,j)
    # Reserve time for every branch rather than spending the run on the first one.
    share = max(0.1, (247-(monotonic()-start))/(55-k))
    with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
        timer = Timer(min(4, 0.68*share), solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is True:
            print("SAT", (i,j), flush=True)
            certify(solver.get_model(), i, j)
            results[i,j] = "SAT-verified"
            break
        if ans is None:
            results[i,j] = "unresolved"
        else:
            proof = solver.get_proof()
            state, detail = check_rup(cnf, proof, monotonic()+min(5, max(1,share)))
            results[i,j] = state
            print((i,j), state, detail, flush=True)
print("Branch matrix, row i contains columns i through 9:")
for i in range(10):
    print(i, [results.get((i,j), "not-run") for j in range(i,10)])
```
