```python
from itertools import combinations_with_replacement
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = monotonic()

def positions(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def hypergraph(B):
    # Use R=8. Negating the local residue identifies this graph with R=16.
    n = 24 * B
    bit = [1 << i for i in range(n)]
    def cell(j, a):
        return bit[24 * (j % B) + a % 24]
    pair = {}
    for x, y in combinations_with_replacement(range(n), 2):
        j, a = divmod(x, 24)
        k, b = divmod(y, 24)
        pair[x, y] = (cell(j+k, a+b), cell(j+k+1, a+b-8))
    # Both singletons are actual edges: all carries low or all carries high.
    excluded = cell(0, 0) | cell(-1, 8)
    E = [set() for _ in range(8)]
    E[1].update(1 << i for i in positions(excluded))
    active = [i for i in range(n) if not bit[i] & excluded]
    for x, y, z in combinations_with_replacement(active, 3):
        j = x//24 + y//24 + z//24
        a = x%24 + y%24 + z%24
        s = bit[x] | bit[y] | bit[z]
        p, q, r = pair[x,y], pair[x,z], pair[y,z]
        lo = s | cell(j,a) | p[0] | q[0] | r[0]
        hi = s | cell(j+2,a-16) | p[1] | q[1] | r[1]
        for e in (lo, hi):
            if not e & excluded:
                E[e.bit_count()].add(e)
        mid = s | cell(j+1,a-8)
        if not mid & excluded:
            for u in p:
                for v in q:
                    t = mid | u | v
                    if not t & excluded:
                        for w in r:
                            e = t | w
                            if not e & excluded:
                                E[e.bit_count()].add(e)
    return E

def direct(B, H, cells):
    N = B*H
    A = sum(1 << x for x in range(N) if 24*(x//H)+(x%H)%24 in cells)
    full = (1 << N)-1
    def shift(v,k):
        return (v >> k) | ((v << (N-k)) & full)
    cubes = 0
    for x in positions(A):
        D = A & shift(A,x)
        for y in positions(D):
            cubes += (D & shift(D,y)).bit_count()
    print("DIRECT", "B,H,N,size,ordered_cubes =", B,H,N,A.bit_count(),cubes,
          "local residues by block =", [[a for a in range(24) if 24*j+a in cells]
                                        for j in range(B)], flush=True)
    assert cubes == 0 and 8*A.bit_count() > 5*N

def run(B):
    E = hypergraph(B)
    n = 24*B
    print("B",B,"edge counts by size after singleton pruning",
          [len(v) for v in E[1:]],flush=True)
    with Solver(name='glucose4') as S:
        def add(e):
            S.add_clause([-i-1 for i in positions(e)])
        for bucket in E[1:6]:
            for e in bucket:
                add(e)
        top = n
        trees = []
        def threshold(cells):
            nonlocal top
            lits = [-i-1 for i in cells]
            t = ITotalizer(lits=lits,ubound=len(lits),top_id=top)
            top = t.top_id
            S.append_formula(t.cnf.clauses)
            trees.append(t)
            return lambda k: [] if k <= 0 else [-t.rhs[len(lits)-k]]
        count = threshold(range(n))
        bonus = {R: threshold([i for i in range(n)
                               if ((i%24 if R==8 else -i%24) < R)])
                 for R in (8,16)}
        def decide(assumptions):
            rounds = 0
            while monotonic()-start < 265:
                S.conf_budget(18000)
                sat = S.solve_limited(assumptions=assumptions)
                if sat is None:
                    continue
                if not sat:
                    return False, rounds
                m = sum(1 << (l-1) for l in S.get_model() if 1 <= l <= n)
                new = []
                for bucket in E[6:]:
                    for e in bucket:
                        if e & m == e:
                            new.append(e)
                            if len(new) >= 1500:
                                break
                    if len(new) >= 1500:
                        break
                if not new:
                    return m, rounds
                for e in new:
                    add(e)
                rounds += 1
            return None, rounds
        res, rounds = decide(count(15*B+1))
        print("B",B,"count >=",15*B+1,":",
              "UNSAT" if res is False else "TIME" if res is None else "SAT",
              "refinements",rounds,"elapsed",round(monotonic()-start,1),flush=True)
        if res is None:
            return False
        if res is not False:
            cells = set(positions(res))
            H = 512
            while 8*sum(H//24 + (i%24 < 8) for i in cells) <= 5*B*H:
                H *= 4
            direct(B,H,cells)
            return False
        for R,H in [(16,256),(8,512)]:
            q = H//24
            target = 5*B*H//8+1
            rows = []
            for k in range(15*B, -1, -1):
                need = target-q*k
                if need > min(B*R,k):
                    break
                res, rounds = decide(count(k)+bonus[R](need))
                rows.append((k,need,"UNSAT" if res is False else
                             "TIME" if res is None else "SAT",rounds))
                if res is not False:
                    print("B,H",B,H,"(cells,bonus,status,refinements)",rows,flush=True)
                    if res is not None:
                        cells = {24*(i//24)+(i%24 if R==8 else -i%24)
                                 for i in positions(res)}
                        direct(B,H,cells)
                    return False
            print("B,H",B,H,"(cells,bonus,status,refinements)",rows,
                  "elapsed",round(monotonic()-start,1),flush=True)
        for t in trees:
            t.delete()
        return True

for B in (1,2,4):
    if not run(B):
        break
```
