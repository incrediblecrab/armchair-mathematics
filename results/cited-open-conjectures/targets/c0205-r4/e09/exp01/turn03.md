```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, prod
import hashlib, json, os, tempfile, zipfile
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose3, Minisat22

# Rebuild the bounded colored-forest orbits without using either checkpoint.
types = {}
for m in range(1, 8):
    for G in ([nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)):
        if m + sum(d == 1 for _, d in G.degree()) > 9:
            continue
        color = nx.bipartite.color(G)
        for side in (0, 1):
            rows = sorted(v for v in G if color[v] == side)
            cols = sorted(set(G) - set(rows))
            a, b = len(rows), len(cols)
            forms = [tuple(sorted(sum(1 << j for j, w in enumerate(p) if w in G[v])
                                  for v in rows)) for p in permutations(cols)]
            R = min(forms)
            aut = forms.count(R) * prod(factorial(k) for k in Counter(R).values())
            key = (a, b, R)
            assert types.setdefault(key, aut) == aut

forests = []
for F in combinations_with_replacement(sorted(types), 3):
    if sum(t[0] for t in F) != 7 or sum(t[1] for t in F) != 7:
        continue
    H, shift = [], 0
    for a, b, R in F:
        H.extend(r << shift for r in R)
        shift += b
    aut = prod(types[t] for t in F) * prod(factorial(k) for k in Counter(F).values())
    w, rem = divmod(factorial(7)**2, aut)
    assert not rem and sum(x.bit_count() for x in H) == 11
    forests.append((F, H, w))
assert (len(forests), sum(w for _, _, w in forests)) == (64, 285988500)

# Direct Boolean cut test, independent of both subset-domain implementations.
# U=selected rows, V=selected columns. Positions 0..6 are high on each side.
# No mixed block is chosen: each selected vertex must have enough unselected
# positions opposite it for its required mixed neighbors.
U, V = list(range(1, 15)), list(range(15, 29))
def instance(H, edge, upper=None):
    T = [sum(1 << i for i in range(7) if H[i] >> j & 1) for j in range(7)]
    i, j = edge
    cnf = [[U[i]], [V[j]]]
    cnf.extend([-U[p], -V[q]] for p in range(7) for q in range(7)
               if H[p] >> q & 1 and (p, q) != edge)
    cnf.extend([-U[p+7], -V[p+7]] for p in range(4))
    for own, opp, fixed in ((U, V, H), (V, U, T)):
        for p in range(14):
            if p < 7:
                residual, pool = 6 - fixed[p].bit_count(), opp[7:]
            else:
                residual, pool = 5 - int(p < 11), opp[:7]
            cnf.extend([-own[p], *(-x for x in subset)]
                       for subset in combinations(pool, 8-residual))
    # >=11 is a relaxation of the necessary equality |U|+|V|=11.
    card = CardEnc.atleast(U+V, bound=11, top_id=28, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    if upper is not None:
        which, limit = upper
        cnf.extend(CardEnc.atmost(U if which == "U" else V, bound=limit,
                                  top_id=card.nv, encoding=EncType.seqcounter).clauses)
    return cnf

def solve(cnf, proof=False):
    with Glucose3(bootstrap_with=cnf, with_proof=proof) as s:
        sat = s.solve()
        if sat:
            true = set(x for x in s.get_model() if x > 0)
            assert all(any((lit in true) if lit > 0 else (-lit not in true)
                           for lit in c) for c in cnf)
        return sat, s.get_proof() if proof and not sat else None

# Check every retained addition by reverse unit propagation only, on a
# separate solver that never calls solve(). Ignoring deletions is sound.
def checked_rup(cnf, trace):
    steps = []
    for line in trace:
        if line.startswith("d"):
            continue
        lits = list(map(int, line.split()))
        assert lits and lits[-1] == 0
        steps.append(lits[:-1])
        if not steps[-1]:
            break
    if not steps or steps[-1]:
        steps.append([])
    with Minisat22() as checker:
        consistent = True
        for clause in cnf:
            if consistent:
                consistent = checker.add_clause(clause, no_return=False)
        for clause in steps:
            if consistent:
                conflict = not checker.propagate(assumptions=[-x for x in clause])[0]
                assert conflict, ("not RUP", clause)
                consistent = checker.add_clause(clause, no_return=False)
        assert not consistent
    return steps

def lines(clauses):
    return "".join(" ".join(map(str, (*c, 0))) + "\n" for c in clauses).encode()

fd, archive = tempfile.mkstemp(prefix="k4n14-checked-", suffix=".zip")
os.close(fd)
records, checked, stats = [], Counter(), Counter()
with zipfile.ZipFile(archive, "w") as z:
    def store(name, data):
        info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(info, data)

    for idx, (F, H, w) in enumerate(forests):
        E = [(i, j) for i in range(7) for j in range(7) if H[i] >> j & 1]
        dr, dc = Counter(i for i, j in E), Counter(j for i, j in E)
        queries = []
        rec = dict(index=idx, components=F, high_row_masks=H, weight=w)
        for e in sorted(E, key=lambda e: (min(dr[e[0]], dc[e[1]]), e)):
            if not solve(instance(H, e))[0]:
                queries.append((e, None))
                rec["stage"] = "single"
                break
        else:
            # At a common tail the V sides are disjoint, and omit all 6-d
            # mixed neighbors of the tail. Dually the U budget at a common
            # head is also 14-(6-d)=8+d.
            for axis, counts, which in ((0, dr, "V"), (1, dc, "U")):
                for v, d in sorted(counts.items(), key=lambda p: -p[1]):
                    if d < 2:
                        continue
                    incident = [e for e in E if e[axis] == v]
                    minima = []
                    for e in incident:
                        lo, hi = 1, 14
                        while lo < hi:
                            mid = (lo + hi) // 2
                            if solve(instance(H, e, (which, mid)))[0]:
                                hi = mid
                            else:
                                lo = mid + 1
                        minima.append(lo)
                    if sum(minima) > 8+d:
                        queries = [(e, (which, t-1)) for e,t in zip(incident,minima)]
                        rec.update(stage="packing", side=which, vertex=v,
                                   minimum_sizes=minima, budget=8+d)
                        print("Packing:", H, which, v, incident, minima, ">", 8+d,
                              flush=True)
                        break
                if queries:
                    break
        assert queries, ("unexcluded", H)
        rec["proofs"] = []
        for j, (e, upper) in enumerate(queries):
            cnf = instance(H, e, upper)
            sat, trace = solve(cnf, proof=True)
            assert not sat
            steps = checked_rup(cnf, trace)
            tag = f"orbit-{idx:02d}/cut-{j}"
            nv = max(abs(x) for clause in cnf for x in clause)
            store(tag+".cnf", f"p cnf {nv} {len(cnf)}\n".encode() + lines(cnf))
            store(tag+".rup", lines(steps))
            rec["proofs"].append(dict(edge=e, upper=upper, tag=tag, additions=len(steps)))
            checked["instances"] += 1
            checked["RUP-additions"] += len(steps)
        stats[rec["stage"]] += 1
        records.append(rec)
    assert stats == {"single":62, "packing":2} and checked["instances"] == 68
    store("manifest.json", json.dumps(records, sort_keys=True, separators=(",",":")).encode())

with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None and len(z.namelist()) == 137
with open(archive, "rb") as f:
    digest = hashlib.file_digest(f, "sha256").hexdigest()
print("Fresh direct-CNF exclusion:", dict(stats), dict(checked))
print("Retained coverage, DIMACS instances and checked RUP proofs:",
      archive, "bytes", os.path.getsize(archive), "SHA-256", digest, flush=True)
```
