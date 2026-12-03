```python
from itertools import combinations
from math import comb
from time import monotonic
from hashlib import sha256
from shutil import which
from pysat.solvers import Glucose4, Minisat22

w = "000000011111111111011001111111111111110000001111111111111001111111111111111000000011111111111110000011111111111000101111111111001011111111110000111111111000101111111000000111110101111111000111111000001110001111000111001100110100000"

def count(n, bits):
    pairs = list(combinations(range(n), 2))
    assert len(bits) == len(pairs) and set(bits) <= {"0", "1"}
    r = dict(zip(pairs, (int(x) for x in bits), strict=True))
    mc = sum(r[a,b] & r[b,c] & r[c,d] & r[d,e] & r[a,e]
             for a,b,c,d,e in combinations(range(n), 5))
    ap = sum(not (r[a,f] | r[b,f] | r[b,e] | r[c,e] | r[c,d])
             for a,b,c,d,e,f in combinations(range(n), 6))
    return mc, ap

base = count(22, w)
print("N=22: tuples", comb(22,5), comb(22,6), "counts", base, flush=True)
assert base == (0, 0)

n = 23
V = range(n)
edges = list(combinations(V, 2))
x = {edge: v for v, edge in enumerate(edges, 1)}
clauses = []
nv = len(edges)

def auxiliary(keys):
    global nv
    out = {}
    for key in keys:
        nv += 1
        out[key] = nv
    return out

triples = [(a,c,e) for a,c,e in combinations(V, 3) if c-a >= 2 and e-c >= 2]
P = auxiliary(sorted({p for a,c,e in triples for p in ((a,c),(c,e))}))
for (i,j), p in P.items():
    for m in range(i+1, j):
        clauses.append([-x[i,m], -x[m,j], p])
for a,c,e in triples:
    clauses.append([-P[a,c], -P[c,e], -x[a,e]])

middles = [(b,e) for b,e in edges if b > 0 and e < n-1 and e-b >= 3]
O, I = auxiliary(middles), auxiliary(middles)
for b,e in middles:
    for a in range(b):
        for f in range(e+1, n):
            clauses.append([x[a,f], x[b,f], O[b,e]])
    for c,d in combinations(range(b+1, e), 2):
        clauses.append([x[c,e], x[c,d], I[b,e]])
    clauses.append([-O[b,e], x[b,e], -I[b,e]])
    if (b,e-1) in O:
        clauses.append([-O[b,e], O[b,e-1]])
    if (b-1,e) in I:
        clauses.append([-I[b,e], I[b-1,e]])

# Pick a near-witness for phase selection only. No hint enters the CNF.
r22 = dict(zip(combinations(range(22), 2), w, strict=True))
best = None
for t in range(22):
    project = [i if i <= t else i-1 for i in V]
    for twin in "01":
        bits = "".join(twin if project[i] == project[j] else
                       r22[project[i],project[j]] for i,j in edges)
        mc, ap = count(n, bits)
        key = (mc+ap, mc, ap, t, twin)
        if best is None or key < best[0]:
            best = key, bits
key, hint = best
print("Best duplicate hint: MC,AP,duplicated 1-based vertex,twin bit",
      key[1], key[2], key[3]+1, key[4], flush=True)

red = {ij: bit == "1" for ij,bit in zip(edges, hint, strict=True)}
phase = {x[ij]: val for ij,val in red.items()}
for (i,j), p in P.items():
    phase[p] = any(red[i,m] and red[m,j] for m in range(i+1,j))
for b,e in middles:
    phase[O[b,e]] = any(not red[a,f] and not red[b,f]
                        for a in range(b) for f in range(e+1,n))
    phase[I[b,e]] = any(not red[c,e] and not red[c,d]
                        for c,d in combinations(range(b+1,e),2))

print("N=23 variables,clauses:", nv, len(clauses),
      "proof checker binary:", which("drat-trim"), flush=True)
start = monotonic()
with Glucose4(bootstrap_with=clauses, with_proof=True) as s:
    s.set_phases([v if flag else -v for v,flag in phase.items()])
    s.conf_budget(300_000)
    result = s.solve_limited()
    print("Unrestricted result:", result, "statistics:", s.accum_stats(),
          "seconds:", round(monotonic()-start, 2), flush=True)
    if result is True:
        model = set(s.get_model())
        bits = "".join("1" if x[ij] in model else "0" for ij in edges)
        counts = count(n, bits)
        print("23-vertex lexicographic bits:", bits)
        print("tuples:", comb(n,5), comb(n,6), "counts:", counts)
        assert counts == (0, 0)
    elif result is False:
        proof = s.get_proof()
        assert proof and proof[-1].strip() == "0"
        print("Proof lines:", len(proof), "SHA256:",
              sha256("\n".join(proof).encode()).hexdigest(), flush=True)
        additions = 0
        with Minisat22(bootstrap_with=clauses) as checker:
            for lineno,line in enumerate(proof, 1):
                if line.startswith("d "):
                    continue
                row = [int(i) for i in line.split()]
                assert row[-1] == 0
                clause = row[:-1]
                ok, _ = checker.propagate(assumptions=[-lit for lit in clause])
                assert not ok, ("non-RUP addition", lineno, clause)
                additions += 1
                if not checker.add_clause(clause, no_return=False):
                    break
            else:
                raise AssertionError("no contradiction reached")
        print("RUP refutation checked; additions through root conflict:", additions)
```
