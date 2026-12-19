```python
from collections import Counter, deque
from itertools import combinations
from random import Random
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def reach(rows, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def path(rows, s, t):
    parent = {s: -1}
    q = deque([s])
    seen = 1 << s
    while q:
        u = q.popleft()
        new = rows[u] & ~seen
        seen |= new
        for v in bits(new):
            parent[v] = u
            if v == t:
                p = [t]
                while p[-1] != s:
                    p.append(parent[p[-1]])
                return p[::-1]
            q.append(v)
    return None

def replacements(rows, x, y):
    n = len(rows)
    original = [1 << (n+i) for i in range(n)] + rows[:]
    original[n+x] &= ~(1 << y)
    residual = original[:]
    for _ in range(3):
        p = path(residual, n+x, y)
        if p is None:
            return None
        for u, v in zip(p, p[1:]):
            residual[u] &= ~(1 << v)
            residual[v] |= 1 << u
    used = [a & ~b for a, b in zip(original, residual)]
    ans = []
    for _ in range(3):
        p = path(used, n+x, y)
        assert p is not None
        for u, v in zip(p, p[1:]):
            used[u] &= ~(1 << v)
        ans.append([x] + [v for v in p if v < n])
    internal = [v for p in ans for v in p[1:-1]]
    assert len(set(internal)) == len(internal)
    assert all(len(p) >= 3 and p[0] == x and p[-1] == y and
               all(rows[u] >> v & 1 for u,v in zip(p,p[1:])) for p in ans)
    return ans

def run(n, w, seconds):
    end = monotonic() + seconds
    m, full = n-2, (1 << n)-1
    E = [(x,y) for x in range(n) for y in range(n) if x != y and
         (max(x,y) >= m or y == x+1 or 1 <= x-y <= w)]
    ids = {e:i for i,e in enumerate(E,1)}
    chain = {(i,i+1) for i in range(m-1)}
    fixed = chain | {(0,m),(0,m+1),(m,m-1),(m+1,m-1)}
    pool = IDPool(start_from=len(E)+1)
    rng = Random(n*100+w)
    dels = [sum(1 << v for v in S) for d in range(3)
            for S in combinations(range(n),d)]
    sol = Minisat22()
    for e in fixed:
        sol.add_clause([ids[e]])
    for v in range(n):
        O = [ids[x,y] for x,y in E if x == v]
        I = [ids[x,y] for x,y in E if y == v]
        for lits,k in [(O,3),(I,3),(O+I,7)]:
            sol.append_formula(CardEnc.atleast(lits,bound=k,vpool=pool).clauses)
    sol.set_phases([-i for i in ids.values()])
    stats, hist = Counter(), Counter()
    reduced_seen = set()
    best = None
    status = "budget"
    while monotonic() < end:
        sol.conf_budget(3000)
        sat = sol.solve_limited()
        if sat is None:
            continue
        if not sat:
            status = "UNSAT"
            break
        stats["models"] += 1
        pos = set(i for i in sol.get_model() if 0 < i <= len(E))
        O, I = [0]*n, [0]*n
        for (u,v), i in ids.items():
            if i in pos:
                O[u] |= 1 << v
                I[v] |= 1 << u
        failed = set()
        for S in dels:
            live = full ^ S
            r = (live & -live).bit_length()-1
            for rows,reverse in [(O,False),(I,True)]:
                L = reach(rows,r,live)
                if L != live:
                    R = live ^ L
                    failed.add((R,L) if reverse else (L,R))
        if failed:
            for L,R in failed:
                c = [ids[x,y] for x,y in E if L >> x & 1 and R >> y & 1]
                assert not pos.intersection(c)
                sol.add_clause(c)
            stats["failed_intact_models"] += 1
            stats["cut_clauses"] += len(failed)
            continue
        stats["intact_models"] += 1
        def nogood(e, paths):
            edges = {e} | {(u,v) for p in paths for u,v in zip(p,p[1:])}
            sol.add_clause([-ids[f] for f in sorted(edges - fixed)])
            stats["path_clauses"] += 1

        # Delete only arcs whose removal preserves connectivity and no-joint.
        order = [e for e in E if e not in fixed and ids[e] in pos]
        rng.shuffle(order)
        for x,y in order:
            od, it = O[x].bit_count(), I[y].bit_count()
            if od <= 3 or it <= 3:
                continue
            if (od == 4 and I[x].bit_count() == 3) or (it == 4 and O[y].bit_count() == 3):
                continue
            paths = replacements(O,x,y)
            if paths:
                nogood((x,y),paths)
                O[x] ^= 1 << y
                I[y] ^= 1 << x
        deg = [(i.bit_count(),o.bit_count()) for i,o in zip(I,O)]
        assert all(min(p)>=3 and sum(p)>=7 for p in deg)
        heavy = [(x,y) for x,y in E if O[x] >> y & 1 and deg[x][1]>3 and deg[y][0]>3]
        bad = {}
        for x,y in heavy:
            if (x,y) not in chain:
                paths = replacements(O,x,y)
                if paths:
                    bad[x,y] = paths
                    nogood((x,y),paths)
        key = tuple(O)
        if key not in reduced_seen:
            reduced_seen.add(key)
            hist[len(bad)] += 1
        score = (len(bad),sum(o.bit_count() for o in O))
        if best is None or score < best[0]:
            best = (score, list(O), len(heavy), len(set(heavy)&chain), bad)
        if not bad:
            arcs = [(x,y) for x,y in E if O[x] >> y & 1]
            traces, witnesses = [], {}
            for S in dels:
                live = full ^ S
                r = (live & -live).bit_length()-1
                f,b = reach(O,r,live),reach(I,r,live)
                assert f == b == live
                traces.append((S,r,f,b))
                if S.bit_count() != 2:
                    continue
                for x,y in arcs:
                    if (x,y) in witnesses or S & ((1<<x)|(1<<y)):
                        continue
                    O[x] ^= 1 << y
                    L = reach(O,x,live)
                    O[x] ^= 1 << y
                    R = live ^ L
                    if R >> y & 1:
                        assert [(u,v) for u,v in arcs if L>>u&1 and R>>v&1] == [(x,y)]
                        witnesses[x,y] = (L,S,R)
            assert len(witnesses) == len(arcs)
            print("HIT", n,w, "arcs",arcs,"degrees(in,out)",deg,
                  "reach(S,root,F,B) masks",traces,"(L,S,R) masks",witnesses,flush=True)
            sol.delete()
            return True
    print("CASE",n,w,status,"counts",dict(stats),
          "distinct reduced candidates by number of removable heavy arcs",sorted(hist.items()),
          "best ((removable,arcs),out-masks,total-heavy,path-heavy,replacement paths)",best,
          flush=True)
    sol.delete()
    return False

for n,w in [(16,3),(16,4),(18,3),(18,4)]:
    if run(n,w,55):
        break
```
