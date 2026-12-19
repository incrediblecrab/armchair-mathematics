```python
from itertools import combinations, product, count
from functools import lru_cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Glucose4, Minisat22

N = 28
vertices = range(N)
pairs = list(combinations(vertices, 2))
order = (0, 8, 1, 7, 2, 6, 3, 5, 4)
steps = tuple(zip(order, order[1:]))

def encode(sizes):
    blocks, start = [], 0
    for s in sizes:
        blocks.append(tuple(range(start, start+s)))
        start += s
    A, B, C, D = blocks
    T, F = 1, -1
    fresh = count(2).__next__
    cnf = [[T]]

    def add(*xs):
        if T not in xs:
            cnf.append([x for x in xs if x != F])

    def conjunction(xs):
        xs = tuple(xs)
        y = fresh()
        for x in xs:
            add(-y, x)
        add(y, *(-x for x in xs))
        return y

    def disjunction(xs):
        return -conjunction(-x for x in xs)

    red = [[F]*N for _ in vertices]
    for X, Y in ((A,B), (B,C), (C,D)):
        for i,j in product(X,Y):
            red[i][j] = fresh()
    for X, Y in ((A,C), (B,D)):
        for i,j in product(X,Y):
            red[i][j] = T

    # P = AB * BC; blue_AD = P * CD, both Boolean products of red matrices.
    P = {(a,c): disjunction(conjunction((red[a][b], red[b][c])) for b in B)
         for a,c in product(A,C)}
    for a,d in product(A,D):
        red[a][d] = -disjunction(conjunction((P[a,c], red[c][d])) for c in C)
    for a,b,c,d in product(*blocks):
        add(-red[a][b], -red[b][c], -red[c][d], -red[a][d])

    # Inward blue paths on [i,j], anchored at i for odd t, at j for even t.
    # Only implications from actual paths to reachability flags are needed.
    @lru_cache(None)
    def reach(i, j, t):
        if j-i+1 < t:
            return F
        if t == 1:
            return T
        if t % 2:
            skip, tail = reach(i,j-1,t), reach(i+1,j,t-1)
        else:
            skip, tail = reach(i+1,j,t), reach(i,j-1,t-1)
        blue = -red[i][j]
        if skip == T or blue == tail == T:
            return T
        if blue == F or tail == F:
            return skip
        if skip == F and T in (blue,tail):
            return tail if blue == T else blue
        y = fresh()
        add(-skip, y)
        add(-blue, -tail, y)
        return y

    for i,j in pairs:
        if j-i >= 8:
            add(red[i][j], -reach(i+1,j,8))
    reach.cache_clear()

    # Redundant short clauses directly from 9-subsets spanning two cliques.
    short = set()
    for X,Y in ((A,B),(B,C),(C,D),(A,D)):
        for v in combinations(X+Y, 9):
            clause = tuple(sorted(x for p,q in steps
                                  if (x := red[min(v[p],v[q])][max(v[p],v[q])]) != F))
            if len(clause) <= 4:
                short.add(clause)
    for clause in sorted(short):
        add(*clause)
    return blocks, red, cnf

def verify_witness(model, blocks, red):
    pos = set(x for x in model if x > 0)
    def val(x):
        return (abs(x) in pos) == (x > 0)
    A,B,C,D = blocks
    r = [[0]*N for _ in vertices]
    for X,Y in ((A,B),(B,C),(C,D)):
        for i,j in product(X,Y):
            r[i][j] = int(val(red[i][j]))
    for X,Y in ((A,C),(B,D)):
        for i,j in product(X,Y):
            r[i][j] = 1
    for a,d in product(A,D):
        r[a][d] = int(not any(r[a][b] and r[b][c] and r[c][d]
                              for b,c in product(B,C)))
    assert all(r[i][j] == val(red[i][j]) for i,j in pairs)
    n4 = c4 = n9 = c9 = 0
    for a,b,c,d in combinations(vertices,4):
        n4 += 1
        c4 += r[a][b] & r[b][c] & r[c][d] & r[a][d]
    for a,b,c,d,e,f,g,h,i in combinations(vertices,9):
        n9 += 1
        if not (r[a][i] or r[b][i] or r[b][h] or r[c][h] or
                r[c][g] or r[d][g] or r[d][f] or r[e][f]):
            c9 += 1
    bits = ''.join(str(r[i][j]) for i,j in pairs)
    print("lex 1=red", bits, "red edges", bits.count("1"),
          "MC4", (c4,n4), "AP9", (c9,n9), flush=True)
    assert (c4,n4,c9,n9) == (0,comb(N,4),0,comb(N,9))

def check_rup(cnf, proof, deadline):
    # Keeping deleted clauses only strengthens the propagation database.
    with Minisat22() as ck:
        for cl in cnf:
            if not ck.add_clause(cl, no_return=False):
                return ("checked", 0)
        n = 0
        for line in proof:
            if line.startswith("d"):
                continue
            n += 1
            if n % 128 == 0 and monotonic() >= deadline:
                return ("check-budget", n-1)
            row = list(map(int,line.split()))
            assert row[-1] == 0
            cl = row[:-1]
            if ck.propagate(assumptions=[-x for x in cl])[0]:
                return ("not-RUP", n)
            if not ck.add_clause(cl, no_return=False):
                return ("checked", n)
        return ("no-final-conflict", n)

profiles = [tuple(8-x for x in e) for e in product(range(5), repeat=4) if sum(e)==4]
assert len(profiles) == len(set(profiles)) == 35
summary = []
for sizes in profiles:
    blocks, red, cnf = encode(sizes)
    with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
        timer = Timer(4.5, solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is True:
            status = "SAT"
            print("WITNESS profile", sizes, flush=True)
            verify_witness(solver.get_model(), blocks, red)
        elif ans is False:
            status = check_rup(cnf, solver.get_proof() or [], monotonic()+2.2)
        else:
            status = "UNKNOWN"
        summary.append((sizes,status))
        print(sizes, status, "conflicts", solver.accum_stats()["conflicts"], flush=True)
print("Totals", {k:sum((s[0] if isinstance(s,tuple) else s)==k for _,s in summary)
                 for k in sorted({s[0] if isinstance(s,tuple) else s for _,s in summary})})
```
