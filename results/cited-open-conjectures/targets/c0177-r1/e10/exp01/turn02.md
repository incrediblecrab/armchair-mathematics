```python
from pathlib import Path
from tempfile import mkdtemp
import runpy

work = Path(mkdtemp(prefix="petersen_s4_sat_", dir="."))
worker = work / "census.py"
worker.write_text(r'''
from itertools import permutations, product, combinations
from collections import Counter
from pathlib import Path
from time import monotonic
import hashlib
import json
from pysat.solvers import Minisat22, Glucose4

root = Path(__file__).resolve().parent
prior = Path.cwd() / "petersen_s4_p740t3wg"
spec = """
000012:30 000102:60 000103:120 000121:30 000123:60 000125:30 000313:30 001012:120 001013:120 001022:15 001023:120 001024:120 001025:60 001033:60 001034:30 001203:60 001204:60 001212:60 001213:120 001214:120 001215:120 001221:30 001223:120 001224:120 001225:60 001231:60 001232:60 001233:120 001234:120 001235:60 001241:60 001242:120 001243:120 001244:120 001251:60 001253:120 001254:120 003113:60 003114:15 003124:60 003133:60 003144:60 003153:30 011112:30 011113:30 011123:60 011125:20 011212:60 011214:120 011215:30 011223:60 011224:60 011225:20 011232:60 011244:120 011245:30 011313:30 011314:60 011323:60 011324:30 011334:60 011343:30 012123:60 012124:60 012125:60 012133:120 012134:30 012135:120 012143:30 012145:120 012313:120 012314:120 012324:120 012325:60 012333:60 012334:120 012335:60 012343:60 012345:60 012353:60 012354:120 012414:120 012425:60 012444:60 012445:60 012454:60 013133:60 013134:60 013233:60 013244:60 013333:60 013344:30 013354:60 013423:60 111012:15 111013:15 111023:10 111025:30 111212:60 111214:120 111215:30 111313:15 111314:60 112032:30 112035:60 112053:5 112315:60 112323:10 112333:30 112512:60 112515:120 113032:30 113042:60 113325:60 113335:30 113352:30 122323:6 122325:15 133232:20 133542:2
"""
orbits = [(tuple(map(int, t)), int(w)) for t, w in (x.split(":") for x in spec.split())]
assert len(orbits) == 120 and sum(w for _, w in orbits) * 1023 == 7798329
if (prior / "orbits.json").is_file():
    assert json.loads((prior / "orbits.json").read_text()) == [[list(t), w] for t, w in orbits]

s4 = list(permutations(range(4)))
s3 = list(permutations(range(3)))
def matching(a, b, c, d):
    return frozenset((frozenset((a,b)), frozenset((c,d))))
M = [matching(0,1,2,3), matching(0,2,1,3), matching(0,3,1,2)]
def quotient(p):
    def act(m):
        return frozenset(frozenset(p[i] for i in e) for e in m)
    return s3.index(tuple(M.index(act(m)) for m in M))
q = list(map(quotient, s4))
fibres = [[i for i in range(24) if q[i] == y] for y in range(6)]
conj = [[s4.index(tuple(g[p[g.index(i)]] for i in range(4))) for p in s4]
        for g in (s4[i] for i in fibres[0] if i)]
fixed = [sum(1 << i for i in range(4) if p[i] == i) for p in s4]

def lifts(index, t):
    path = prior / f"{index}.bin"
    if path.is_file():
        data = path.read_bytes()
    else:
        raw = bytearray()
        for a in product(*(fibres[y] for y in t)):
            f = 15
            for x in a:
                f &= fixed[x]
            if not f and all(a < tuple(row[x] for x in a) for row in conj):
                raw.extend(a)
        data = bytes(raw)
    assert len(data) == 6 * 1023
    for j in range(0, len(data), 6):
        a = data[j:j+6]
        assert tuple(q[x] for x in a) == t
        yield a

tree = [(i,i+1) for i in range(4)] + [(i,i+5) for i in range(5)]
chords = [(4,0),(5,7),(7,9),(9,6),(6,8),(8,5)]
base = [[] for _ in range(40)]
for u,v in tree:
    for i in range(4):
        base[4*u+i].append(4*v+i)
        base[4*v+i].append(4*u+i)

def graph(a):
    adj = [z.copy() for z in base]
    for (u,v), x in zip(chords,a):
        for i,j in enumerate(s4[x]):
            adj[4*u+i].append(4*v+j)
            adj[4*v+j].append(4*u+i)
    return adj

V = range(40)
radii = (1,1,2,3)
bits = [1 << i for i in V]
higher = [(1 << 40) - (2 << i) for i in V]
X = [tuple(range(4*i+1, 4*i+5)) for i in V]
exactly = [cl for row in X for cl in (row, *((-a,-b) for a,b in combinations(row,2)))]
def conflict_table(colors):
    return [[tuple((-X[i][c],-X[j][c]) for c in colors) for j in V] for i in V]
one, two, three = (conflict_table(cs) for cs in ((0,1,2,3),(2,3),(3,)))

def full_cnf(adj):
    # Closed balls: a union over the three neighbours includes the centre.
    b1 = [bits[u] | bits[a] | bits[b] | bits[c] for u,(a,b,c) in enumerate(adj)]
    b2 = [b1[a] | b1[b] | b1[c] for a,b,c in adj]
    cnf = exactly.copy()
    for u,(a,b,c) in enumerate(adj):
        for v in (a,b,c):
            if v > u:
                cnf.extend(one[u][v])
        for shell, table in (((b2[u] & ~b1[u]), two[u]),
                             (((b2[a] | b2[b] | b2[c]) & ~b2[u]), three[u])):
            mask = shell & higher[u]
            while mask:
                bit = mask & -mask
                cnf.extend(table[bit.bit_length()-1])
                mask ^= bit
    return cnf

def verify(adj, col):
    # Independent ordinary BFS, not the CNF's bit-mask distance calculation.
    groups = [[v for v in V if col[v] == c] for c in range(4)]
    diameter = 0
    for u in V:
        distance = [-1]*40
        distance[u] = 0
        queue = [u]
        for v in queue:
            nxt = distance[v] + 1
            for w in adj[v]:
                if distance[w] == -1:
                    distance[w] = nxt
                    queue.append(w)
        assert len(queue) == 40
        diameter = max(diameter, distance[queue[-1]])
        c = col[u]
        assert all(w == u or distance[w] > radii[c] for w in groups[c])
    return diameter

def totals():
    raw, weighted = Counter(), Counter()
    h = hashlib.sha256()
    completed = []
    for i,(_, weight) in enumerate(orbits):
        p = root / f"{i}.json"
        if not p.exists():
            continue
        data = json.loads(p.read_text())
        witnesses = (root / f"{i}.witness").read_bytes()
        assert len(witnesses) == 1023*10 and hashlib.sha256(witnesses).hexdigest() == data["sha256"]
        h.update(witnesses)
        assert sum(data["diameters"].values()) == 1023
        for d,n in data["diameters"].items():
            raw[int(d)] += n
            weighted[int(d)] += weight*n
        completed.append(i)
    print("completed orbits:", len(completed), "next missing:", next((i for i in range(120) if i not in completed), None))
    print("BFS-verified SAT:", sum(raw.values()), "orbit-weighted:", sum(weighted.values()))
    print("diameter histograms, tested / weighted:", sorted(raw.items()), sorted(weighted.items()))
    if len(completed) == 120:
        assert sum(raw.values()) == 122760 and sum(weighted.values()) == 7798329
        print("all packed witnesses SHA256:", h.hexdigest())
    return completed

def run(seconds=242):
    start = monotonic()
    for i,(t,weight) in enumerate(orbits):
        if (root / f"{i}.json").exists():
            continue
        hist = Counter()
        out = bytearray()
        for j,a in enumerate(lifts(i,t)):
            adj = graph(a)
            cnf = full_cnf(adj)
            with Minisat22(bootstrap_with=cnf) as solver:
                sat = solver.solve()
                model = solver.get_model() if sat else None
            if not sat:
                print("Potential UNSAT: orbit/lift", i,j, "six permutations", [s4[x] for x in a], flush=True)
                with Glucose4(bootstrap_with=cnf, with_proof=True) as prover:
                    assert not prover.solve()
                    proof = prover.get_proof()
                case = {"orbit":i, "lift":j, "perms":[s4[x] for x in a], "cnf":cnf, "proof":proof}
                (root/"candidate.json").write_text(json.dumps(case))
                print("Saved full CNF and proof:", root/"candidate.json", "clauses:", len(cnf), "proof lines:",len(proof))
                return
            pos = {x for x in model if x > 0}
            col = []
            for row in X:
                (c,) = [k for k,x in enumerate(row) if x in pos]
                col.append(c)
            d = verify(adj,col)
            hist[d] += 1
            out.extend(sum(col[k+b] << (2*b) for b in range(4)) for k in range(0,40,4))
            if i == 0 and j == 0:
                print("first case: permutations", [s4[x] for x in a], "CNF clauses", len(cnf),
                      "diameter", d, "witness in vertex order 4*u+s:",
                      "".join("ABCD"[c] for c in col), flush=True)
        assert sum(hist.values()) == 1023
        (root/f"{i}.witness").write_bytes(out)
        (root/f"{i}.json").write_text(json.dumps({"diameters":hist, "sha256":hashlib.sha256(out).hexdigest()}))
        elapsed = monotonic()-start
        if i % 20 == 0:
            print("finished orbit", i, "elapsed seconds", round(elapsed,1), flush=True)
        if elapsed >= seconds:
            break
    totals()
''')
print("worker:", worker.resolve(), flush=True)
runpy.run_path(str(worker))["run"]()
```
