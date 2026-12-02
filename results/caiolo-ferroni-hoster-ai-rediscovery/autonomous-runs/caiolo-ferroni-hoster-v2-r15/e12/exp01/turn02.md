```python
from pathlib import Path
import pickle
import time

work = Path("/tmp/dual_chow_gain_p3tz5i2b")
exec(compile((work / "engine.py").read_text(), str(work / "engine.py"), "exec"))
import networkx as nx

start = time.monotonic()
with (work / "rank9.pkl").open("rb") as f:
    first = pickle.load(f)

# Generate every eight-vertex graph up to isomorphism. Up to complementation
# it has <=14 edges, hence a vertex of degree <=3 whose deletion is in the atlas.
atlas7 = [canon(7, graph(F.edges)) for F in nx.graph_atlas_g() if len(F) == 7]
eight = set()
full8 = (1 << 28)-1
for m in atlas7:
    deg = [a.bit_count() for a in adj(7, m)]
    for d in range(4):
        if m.bit_count()+d > 14:
            continue
        for ns in combinations(range(7), d):
            if any(deg[i]+(i in ns) < d for i in range(7)):
                continue
            z = m | (sum(1 << i for i in ns) << 21)
            eight.add(canon(8, z))
eight.update(canon(8, full8 ^ m) for m in tuple(eight))
assert (len(atlas7), len(eight)) == (1044, 12346)

schedule = {m: names[0] for m, (names, *_) in first.items()}
members = {}
for a, internal in ((7, atlas7), (8, sorted(eight))):
    base = graph((i, j) for i in range(a) for j in range(a, 9))
    members[a] = set()
    for z in internal:
        m = canon(9, base | z)
        members[a].add(m)
        schedule.setdefault(m, ("bipartite", a, 9-a, z))
print("Exhaustive rank-nine union:", len(schedule),
      "large-part class sizes:", {i: len(v) for i, v in members.items()},
      "generation seconds:", round(time.monotonic()-start, 1), flush=True)

checkpoint = work / "rank9_exhaustive.pkl"
if checkpoint.exists():
    with checkpoint.open("rb") as f:
        checked = pickle.load(f)
else:
    checked = {}
    for m, (_, rows, counts, pos) in first.items():
        assert all(pos) and counts[0] == (4, 4, 0, 0)
        checked[m] = (rows, "g>0", counts[0])

def axis_certificate(p):
    return not p.is_zero and all(c >= 0 for c in p.all_coeffs())

exceptions = []
added = 0
for m, name in schedule.items():
    if m in checked:
        continue
    rows = gamma(9, m)
    s = sturm([value(row, 1) for row in rows])
    ps = parameter_polys(rows)  # quartic leading coefficient, constant, discriminant
    if all(axis_certificate(p) for p in ps):
        status = "g>0"
    elif all(p.eval(1) > 0 and axis_certificate(p.shift(1)) for p in ps):
        status = "g>=1"
    else:
        status = "isolate"
    checked[m] = (rows, status, s)
    added += 1
    if status == "isolate" or s != (4, 4, 0, 0):
        trials = {z: sturm([value(row, z) for row in rows])
                  for z in (1, 2, 3, 5, 10, 100, 10**6)}
        exceptions.append((m, name, status, trials))
        if any(v[0] > v[1]-v[3] for v in trials.values()):
            print("NONREAL CANDIDATE", exceptions[-1], rows, flush=True)
            break
    if added % 1000 == 0:
        print("checked", len(checked), "elapsed", round(time.monotonic()-start, 1), flush=True)
    if time.monotonic()-start > 235:
        break

with checkpoint.open("wb") as f:
    pickle.dump(checked, f, protocol=pickle.HIGHEST_PROTOCOL)
with (work / "rank9_schedule.pkl").open("wb") as f:
    pickle.dump(schedule, f, protocol=pickle.HIGHEST_PROTOCOL)
print("completed/scheduled", len(checked), len(schedule),
      "certificate/Sturm histogram", dict(Counter((z, s) for _, z, s in checked.values())))
print("large-part coverage", {a: (len(ms.intersection(checked)), len(ms)) for a, ms in members.items()})
print("exceptions", len(exceptions), exceptions[:8])
print("seconds", round(time.monotonic()-start, 1))
```
