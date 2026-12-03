```python
from functools import cache
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Glucose4

n = 25
V = range(n)
pairs = list(combinations(V, 2))
edge = {p: k for k, p in enumerate(pairs, 1)}
word = tuple(map(int, "1661313604324400057575722"))
assert len(word) == n
seed = {p for p in pairs if (word[p[0]] - word[p[1]]) % 8 in (1, 4, 7)}

def blue_paths(red):
    blue = [[False] * n for _ in V]
    for i, j in pairs:
        blue[i][j] = (i, j) not in red
    for a,b,c,d,e,f,g,h,i,j,k in combinations(V, 11):
        if (blue[a][k] and blue[b][k] and blue[b][j] and blue[c][j]
            and blue[c][i] and blue[d][i] and blue[d][h] and blue[e][h]
            and blue[e][g] and blue[f][g]):
            yield ((a,k),(b,k),(b,j),(c,j),(c,i),(d,i),(d,h),(e,h),(e,g),(f,g))

cnf = CNF()
for a,b,c in combinations(V, 3):
    cnf.append([-edge[a,b], -edge[a,c], -edge[b,c]])

T = len(edge) + 1
cnf.append([T])
seed_values = {v: p in seed for p,v in edge.items()}
seed_values[T] = True
top = T

def clause(*lits):
    if T not in lits:
        cnf.append([v for v in lits if v != -T])

def seed_true(lit):
    return seed_values[abs(lit)] == (lit > 0)

@cache
def state(t, i, j, high):
    global top
    if t == 0:
        return T
    if j - i < t:
        return -T
    if high:
        skip = state(t, i+1, j, True)
        inner = state(t-1, i, j-1, False)
    else:
        skip = state(t, i, j-1, False)
        inner = state(t-1, i+1, j, True)
    r = edge[i,j]
    top += 1
    z = top
    # z iff skip OR (NOT r AND inner).
    clause(-skip, z)
    clause(r, -inner, z)
    clause(-z, skip, -r)
    clause(-z, skip, inner)
    seed_values[z] = seed_true(skip) or (not seed_true(r) and seed_true(inner))
    return z

for i in V:
    clause(-state(10, i, n-1, False))

# Every red neighbourhood is a blue clique, hence has size at most 10.
for i in V:
    incident = [edge[min(i,j),max(i,j)] for j in V if j != i]
    enc = CardEnc.atmost(incident, bound=10, top_id=top, encoding=EncType.seqcounter)
    cnf.extend(enc.clauses)
    top = enc.nv

# These clauses and the initial phases guide search but fix no edge.
seed_paths = list(blue_paths(seed))
for path in seed_paths:
    cnf.append([edge[p] for p in path])
print("N", n, "variables", cnf.nv, "clauses", len(cnf.clauses),
      "seed blue AP11", len(seed_paths), flush=True)

with Glucose4(bootstrap_with=cnf.clauses, with_proof=True) as s:
    s.set_phases([v if val else -v for v,val in seed_values.items()])
    timer = Timer(200, s.interrupt)
    timer.daemon = True
    start = monotonic()
    timer.start()
    try:
        result = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("unrestricted", result, "seconds", round(monotonic()-start, 2),
          "stats", s.accum_stats(), flush=True)
    if result is True:
        positive = set(v for v in s.get_model() if v > 0)
        red = {p for p in pairs if edge[p] in positive}
        adj = [set() for _ in V]
        for i,j in red:
            adj[i].add(j)
            adj[j].add(i)
        for i,j in pairs:
            if j not in adj[i] and not (adj[i] & adj[j]):
                red.add((i,j))
                adj[i].add(j)
                adj[j].add(i)
        tri = sum((a,b) in red and (a,c) in red and (b,c) in red
                  for a,b,c in combinations(V,3))
        ap = sum(1 for _ in blue_paths(red))
        addable = sum(not (adj[i] & adj[j]) for i,j in pairs if (i,j) not in red)
        print("maximalized red edges (1-based)", [(i+1,j+1) for i,j in sorted(red)])
        print("triples", comb(n,3), "red MC3", tri, "11-subsets", comb(n,11),
              "blue AP11", ap, "addable red edges", addable)
        assert (tri, ap, addable) == (0, 0, 0)
    elif result is False:
        from pathlib import Path
        from tempfile import mkdtemp
        out = Path(mkdtemp(prefix="mc3-ap11-proof-", dir="."))
        cnf.to_file(str(out / "instance.cnf"))
        proof = s.get_proof()
        with (out / "proof.drat").open("w") as f:
            for line in proof:
                print(line, file=f)
        print("UNSAT proof awaiting independent check:", out, "lines", len(proof))
```
