```python
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

rows = [int(x, 16) for x in
        "1fe8000 1557600 1fe8000 1557600 1fe8000 1557600 1fe8000 1557600 1557600 aa89aa aa89aa 1557600 aa89aa aa89aa aa89aa 17655 aa89aa 17655 9ff 17655 9ff 17655 9ff 17655 9ff".split()]
# Delete vertex 2 of the previous near miss. Count directly, after relabelling.
v = [i for i in range(25) if i != 1]
r24 = [[bool(rows[i] & (1 << j)) for j in v] for i in v]
tri = sum(r24[a][b] and r24[a][c] and r24[b][c]
          for a,b,c in combinations(range(24), 3))
ap = sum(not (r24[a][k] or r24[b][k] or r24[b][j] or r24[c][j]
              or r24[c][i] or r24[d][i] or r24[d][h] or r24[e][h]
              or r24[e][g] or r24[f][g])
         for a,b,c,d,e,f,g,h,i,j,k in combinations(range(24), 11))
print("N=24 direct census:", comb(24,3), tri, comb(24,11), ap, flush=True)
assert tri == ap == 0

def instance(n, m, bounds):
    # E_t(i,j): a blue prefix of t edges ending at i (even t) or j
    # (odd t), with all previous lows < i and all previous highs > j.
    pairs = list(combinations(range(n), 2))
    edge = {p: k for k,p in enumerate(pairs, 1)}
    T = len(edge) + 1
    nv = T
    clauses = [[T]]
    def add(*c):
        if T not in c:
            clauses.append([x for x in c if x != -T])
    for a,b,c in combinations(range(n),3):
        add(-edge[a,b], -edge[a,c], -edge[b,c])

    def atmost(xs, k):
        nonlocal nv
        k -= xs.count(T)
        xs = [x for x in xs if abs(x) != T]
        if k < 0:
            clauses.append([])
        elif k == 0:
            clauses.extend([[-x] for x in xs])
        elif len(xs) > k:
            enc = CardEnc.atmost(xs, k, top_id=nv, encoding=EncType.seqcounter)
            nv = enc.nv
            clauses.extend(enc.clauses)

    for i in range(n):
        atmost([edge[tuple(sorted((i,j)))] for j in range(n) if j != i], m-1)

    layer = {(i,j): T for i in range(n) for j in range(i,n)}
    for t in range(1, m):
        nex = {}
        for i in range(n):
            for j in range(n-1, i-1, -1):
                prev = (i-1,j) if t % 2 else (i,j+1)
                if prev not in layer:
                    nex[i,j] = -T
                    continue
                skip = nex[prev]
                inner = layer[prev]
                e = edge[prev]
                if inner == -T:
                    z = skip
                elif skip == -T and inner == T:
                    z = -e
                else:
                    nv += 1
                    z = nv
                    add(-skip, z)
                    add(e, -inner, z)
                    add(-z, skip, -e)
                    add(-z, skip, inner)
                nex[i,j] = z
        layer = nex
        remaining_vertices = m-t
        if remaining_vertices == 1:
            for i in range(n):
                add(-layer[i,i])
        elif remaining_vertices in bounds:
            # At a cut, every reachable endpoint can supply the start of
            # the remaining path. Its induced ordered graph must avoid that
            # path, reversed for odd t (same Ramsey bound by reflection).
            for k in range(n):
                xs = ([layer[k,j] for j in range(k,n)] if t%2 else
                      [layer[i,k] for i in range(k+1)])
                atmost(xs, bounds[remaining_vertices]-1)
    return edge, clauses, nv

def solve(n, m, bounds, seconds, proof):
    edge, clauses, nv = instance(n, m, bounds)
    with Glucose4(bootstrap_with=clauses, with_proof=proof) as s:
        if n == 25:
            s.set_phases([e if rows[i] & (1<<j) else -e for (i,j),e in edge.items()])
        timer = Timer(seconds, s.interrupt)
        timer.daemon = True
        timer.start()
        start = monotonic()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        print("n,m", n,m, "vars,clauses", nv,len(clauses), "answer", ans,
              "sec", round(monotonic()-start,2), "conflicts", s.accum_stats()['conflicts'],
              flush=True)
        if ans is True:
            pos = set(s.get_model())
            return ans, {p for p,e in edge.items() if e in pos}
        if ans is False and proof:
            return ans, (clauses,s.get_proof())
        return ans, None

def check_rup(clauses, proof, deadline):
    # Ignoring deletions is sound for RUP. A non-RUP addition is not accepted.
    if not proof or proof[-1].strip() != "0":
        return False, 0
    with Minisat22(bootstrap_with=clauses) as chk:
        for i,line in enumerate(proof,1):
            if i%1000 == 0 and monotonic() >= deadline:
                return False,i
            if line.startswith("d"):
                continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok, _ = chk.propagate(assumptions=[-x for x in c])
            if ok:
                return False,i
            chk.add_clause(c)
        return True,len(proof)

# Prove only auxiliary cut bounds usable in the unrestricted N=25 instance.
# The path on two vertices has bound 3 by the red triangle itself.
bounds = {2:3}
deadline = monotonic()+265
for m,cap in [(3,2),(4,3),(5,5),(6,8),(7,12),(8,15),(9,18),(10,18)]:
    n = (5*(m-1)+1)//2
    ans, cert = solve(n,m,bounds,cap,True)
    if ans is False:
        valid, lines = check_rup(*cert, min(deadline, monotonic()+8))
        print("auxiliary RUP", m, valid, "lines processed", lines, flush=True)
        if valid:
            bounds[m] = n
    elif ans is True:
        print("auxiliary proposed upper bound not used", flush=True)

print("proved cut bounds used at 25:", bounds, flush=True)
ans, data = solve(25,11,bounds,max(1,deadline-monotonic()-12),True)
if ans is False:
    ok, count = check_rup(*data, deadline+9)
    print("unrestricted UNSAT proof independently checked:", ok, "lines processed", count)
elif ans is True:
    red = data
    adj = [set() for _ in range(25)]
    for i,j in red:
        adj[i].add(j)
        adj[j].add(i)
    for i,j in combinations(range(25),2):
        if j not in adj[i] and not adj[i].intersection(adj[j]):
            red.add((i,j))
            adj[i].add(j)
            adj[j].add(i)
    tr = sum(b in adj[a] and c in adj[a] and c in adj[b]
             for a,b,c in combinations(range(25),3))
    count = sum(not (k in adj[a] or k in adj[b] or j in adj[b] or j in adj[c]
                     or i in adj[c] or i in adj[d] or h in adj[d] or h in adj[e]
                     or g in adj[e] or g in adj[f])
                for a,b,c,d,e,f,g,h,i,j,k in combinations(range(25),11))
    print("25 red edges (1-based)", [(i+1,j+1) for i,j in sorted(red)])
    print("independent census:", comb(25,3),tr,comb(25,11),count)
    assert tr == count == 0
```
