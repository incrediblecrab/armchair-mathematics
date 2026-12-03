```python
from itertools import combinations, permutations
from multiprocessing import get_context
from time import monotonic

P = (0, 8, 1, 7, 2, 6, 3, 5, 4)
orient = (P, tuple(8-x for x in P))

def certify(n, blue):
    def red(i, j):
        return (min(i, j), max(i, j)) not in blue
    V = range(n)
    counts = [sum(all(red(s[i], s[j]) for i, j in zip(p, p[1:]))
                  for s in combinations(V, 9)) for p in orient]
    tri = sum(all(e in blue for e in combinations(t, 2))
              for t in combinations(V, 3))
    print("n, blue edges, forward, reflected, triangles:",
          n, len(blue), *counts, tri, flush=True)
    assert counts == [0, 0] and tri == 0
    print("Blue edges (all others red):", sorted(blue), flush=True)

# The previous peeling test was necessary, not sufficient: several edges
# of an actual path can disappear during one pass. For exact recognition,
# the NEW edge need only be red; the PREDECESSOR must carry the old state.
# Store possible last edges as bit sets of right endpoints for each left.
def avoids(rows):
    for start in (0, 1):
        cur = rows
        for step in range(7):
            if (start + step) % 2 == 0:
                seen = 0
                nxt = []
                for red, old in zip(rows, cur):
                    nxt.append(red & seen)
                    seen |= old
            else:
                nxt = [red & ((1 << max(0, old.bit_length()-1))-1)
                       for red, old in zip(rows, cur)]
            cur = nxt
        if any(cur):
            return False
    return True

def split_block_search():
    V = range(5)
    orders = [p for p in permutations(V) if p[0] == 0]
    tested = 0
    start = monotonic()
    for cuts in combinations(range(1, 19), 4):
        sizes = tuple(b-a for a, b in zip((0,)+cuts, cuts+(19,)))
        if any(sizes[x]+sizes[(x+2)%5] > 8 for x in V):
            continue
        for p in orders:
            for i, x in enumerate(p):
                for k in range(1, sizes[x]):
                    for insert in range(i+2, 6):
                        blocks = [(z, sizes[z]) for z in p]
                        blocks[i] = (x, k)
                        blocks.insert(insert, (x, sizes[x]-k))
                        w = tuple(z for z, count in blocks for _ in range(count))
                        masks = [sum(1 << j for j, v in enumerate(w)
                                     if (v-z)%5 not in (1, 4)) for z in V]
                        rows = [masks[z] & (-2 << j) for j, z in enumerate(w)]
                        tested += 1
                        if avoids(rows):
                            print("19-vertex six-block word:", w,
                                  "orders tested:", tested, flush=True)
                            certify(19, {(i,j) for i,j in combinations(range(19),2)
                                         if (w[i]-w[j])%5 in (1,4)})
                            return True
                        if tested % 2048 == 0 and monotonic()-start > 25:
                            print("Six-block search budget reached:", tested, flush=True)
                            return False
    print("Six-block search exhausted:", tested, flush=True)
    return False

def lower_sat():
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    from pysat.card import CardEnc
    n = 19
    V = range(n)
    pairs = list(combinations(V,2))
    pool = IDPool()
    B = {e: pool.id() for e in pairs}
    cnf = [[-B[i,j],-B[i,k],-B[j,k]] for i,j,k in combinations(V,3)]
    def either(a,b):
        t = pool.id()
        cnf.extend(([-a,t],[-b,t],[a,b,-t]))
        return t
    for v in V:
        cnf.extend(CardEnc.atmost([B[e] for e in pairs if v in e],
                                  8,vpool=pool).clauses)
    for start in (True,False):
        cur = {p:-x for p,x in B.items()}
        lo, hi = 0,n-1
        for step in range(7):
            col = start != bool(step%2)
            scans = ([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                     if col else
                     [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
            nxt = {}
            for scan in scans:
                seen = cur[scan[0]]
                for pos, p in enumerate(scan[1:], 1):
                    if step == 6:
                        cnf.append([-seen,B[p]])
                    else:
                        nxt[p] = -either(-seen,B[p])
                    if pos+1 < len(scan):
                        seen = either(seen,cur[p])
            cur = nxt
            lo += int(col)
            hi -= int(not col)
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        sat = solver.solve()
        print("Exact 19-vertex recurrence SAT:", sat, solver.accum_stats(), flush=True)
        if sat:
            model = set(solver.get_model())
            certify(n,{e for e in pairs if B[e] in model})

if not split_block_search():
    job = get_context("fork").Process(target=lower_sat)
    job.start()
    job.join(245)
    if job.is_alive():
        job.terminate()
        job.join()
        print("19-vertex exact SAT timed out; no inference from timeout.")
    elif job.exitcode != 0:
        print("19-vertex run failed:", job.exitcode)
```
