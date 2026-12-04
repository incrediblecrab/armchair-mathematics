```python
from itertools import combinations, islice
from pathlib import Path
from math import comb
from time import monotonic
import hashlib, tempfile
import numpy as np
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(tempfile.mkdtemp(prefix="mc6-ap7-triples-", dir="."))
print("artifact directory:", out, flush=True)
N = 33
pairs = list(combinations(range(N), 2))
def distance(i, j):
    d = abs(i//3 - j//3)
    return min(d, 11-d)

free = [(i,j) for i,j in pairs if distance(i,j) in (1,2)]
assert len(free) == 198
var = {p:v for v,p in enumerate(free,1)}
E = np.zeros((N,N), dtype=np.uint8)
for i,j in pairs:
    E[i,j] = E[j,i] = var.get((i,j), 199 if distance(i,j)>=3 else 0)

orders = {6:(0,1,2,3,4,5,0), 7:(0,6,1,5,2,4,3)}
T, X = {}, {}
for h,order in orders.items():
    ts, xs = [], []
    it = combinations(range(N), h)
    total = 0
    while batch := list(islice(it, 32768)):
        t = np.asarray(batch, dtype=np.uint8)
        x = E[t[:,order[:-1]], t[:,order[1:]]]
        keep = (x != (0 if h == 6 else 199)).all(axis=1)
        ts.append(t[keep])
        xs.append(x[keep])
        total += len(t)
    assert total == comb(N,h)
    T[h], X[h] = np.concatenate(ts), np.concatenate(xs)
    print("tuple size, total, not already blocked by fixed colours:",
          h, total, len(T[h]), flush=True)

def bad(h, red):
    lookup = red if h == 6 else ~red
    return np.flatnonzero(lookup[X[h]].all(axis=1))

cyclic = np.r_[False, [distance(i,j)==2 for i,j in free], True]
cut = cyclic.copy()
for (i,j),v in var.items():
    if i//3 == 0 and j//3 == 10:
        cut[v] = True

seeds = []
for name,red in (("cyclic",cyclic), ("cut",cut)):
    hits = {h:bad(h,red) for h in (6,7)}
    print(name, "red MC6, blue AP7:", len(hits[6]), len(hits[7]), flush=True)
    if name == "cyclic":
        assert len(hits[6]) == 0 and len(hits[7]) > 0
    else:
        assert len(hits[6]) == 729 and len(hits[7]) == 0
        assert np.all(T[6][hits[6]]//3 == np.arange(0,11,2))
    seeds.append(hits)

def count_direct(red):
    A = [[False]*N for _ in range(N)]
    for i,j in pairs:
        d = distance(i,j)
        val = bool(red[var[i,j]]) if d in (1,2) else d>=3
        A[i][j] = A[j][i] = val
    r = sum(A[a][b] and A[b][c] and A[c][d] and A[d][e] and A[e][f] and A[a][f]
            for a,b,c,d,e,f in combinations(range(N),6))
    b = sum(not (A[a][g] or A[b][g] or A[b][f] or A[c][f] or A[c][e] or A[d][e])
            for a,b,c,d,e,f,g in combinations(range(N),7))
    return r,b

rng = np.random.default_rng(413)
clauses = {}
s = Glucose4(with_proof=True)
s.add_clause([198,-198])
s.set_phases([v if cut[v] else -v for v in range(1,199)])
log = (out/"witness-tuples.txt").open("w")
def add(h, indices):
    for idx in indices:
        row = X[h][idx]
        c = tuple(sorted((-int(v) if h==6 else int(v))
                         for v in row if 1 <= v <= 198))
        if c not in clauses:
            clauses[c] = h
            s.add_clause(list(c))
            print(*map(int,T[h][idx]), file=log)
    log.flush()

for hits in seeds:
    for h in (6,7):
        add(h,hits[h])

def search():
    rounds = 0
    while monotonic()-start < 195:
        s.conf_budget(3000)
        result = s.solve_limited()
        if result is None:
            continue
        if not result:
            return "UNSAT",rounds
        red = cut.copy()
        for lit in s.get_model():
            red[abs(lit)] = lit>0
        hits = {h:bad(h,red) for h in (6,7)}
        if not any(map(len,hits.values())):
            r,b = count_direct(red)
            mask = sum(1<<(v-1) for v in range(1,199) if red[v])
            print("CANDIDATE lex-free LSB-first red mask:", hex(mask),
                  "independent exhaustive counts:", r,comb(N,6),b,comb(N,7), flush=True)
            assert (r,b)==(0,0)
            (out/"mask.txt").write_text(hex(mask)+"\n")
            return "SAT",rounds
        old = len(clauses)
        for h,idx in hits.items():
            add(h,idx if len(idx)<=512 else rng.choice(idx,512,replace=False))
        assert len(clauses)>old
        rounds += 1
        if rounds%100==0:
            print("round, clauses, elapsed:", rounds,len(clauses),round(monotonic()-start,1),flush=True)
    return "BUDGET",rounds

result, rounds = search()
log.close()
print("result, rounds, MC/AP clauses, stats:", result,rounds,
      [sum(h==k for h in clauses.values()) for k in (6,7)],s.accum_stats(),flush=True)

if result=="UNSAT":
    proof = s.get_proof() or []
    if not proof or proof[-1].strip()!="0":
        proof.append("0")
    proofpath = out/"trace.drup"
    proofpath.write_text("\n".join(proof)+"\n")
    s.delete()
    # Reconstruct each input clause independently from the saved vertex tuple.
    checked = []
    edge_id = {p:i+1 for i,p in enumerate(
        (a,b) for a,b in combinations(range(33),2)
        if (b//3-a//3) in (1,2,9,10))}
    assert len(edge_id)==198
    for line in (out/"witness-tuples.txt").read_text().splitlines():
        t = tuple(map(int,line.split()))
        assert tuple(sorted(set(t)))==t and 0<=t[0]<=t[-1]<33
        if len(t)==6:
            walk = t+(t[0],)
            sign = -1
        else:
            assert len(t)==7
            a,b,c,d,e,f,g = t
            walk = (a,g,b,f,c,e,d)
            sign = 1
        cl = []
        for u,v in zip(walk,walk[1:]):
            p = tuple(sorted((u,v)))
            if p in edge_id:
                cl.append(sign*edge_id[p])
            else:
                fixed_red = p[0]//3 != p[1]//3
                assert fixed_red == (sign==-1)
        checked.append(sorted(cl))
    assert {tuple(c) for c in checked} == clauses.keys()
    dimacs = "p cnf 198 %d\n"%len(checked) + "".join(
        " ".join(map(str,c))+" 0\n" for c in checked)
    (out/"family-core.cnf").write_text(dimacs)
    print("CNF SHA256:",hashlib.sha256(dimacs.encode()).hexdigest(),
          "trace lines:",len(proof),flush=True)
    # No solve calls in this checker. Retaining deleted clauses is valid for RUP.
    with Minisat22(bootstrap_with=checked) as check:
        steps = 0
        final = False
        for line in proofpath.read_text().splitlines():
            if line.startswith("d"):
                continue
            lits = list(map(int,line.split()))
            assert lits[-1]==0
            c = lits[:-1]
            ok,_ = check.propagate(assumptions=[-l for l in c])
            assert not ok, ("non-RUP", steps, c)
            check.add_clause(c)
            steps += 1
            if not c:
                final = True
                break
        assert final
    print("CHECKED contradiction; RUP additions through empty clause:",steps,
          "trace SHA256:",hashlib.sha256(proofpath.read_bytes()).hexdigest(),flush=True)
else:
    s.delete()
```
