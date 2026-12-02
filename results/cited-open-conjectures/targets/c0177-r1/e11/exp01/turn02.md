```python
from pathlib import Path
from itertools import permutations
from collections import Counter
from math import comb
import json
import sys
import time

work = Path("/tmp/petersen_ports_3taf_69h")
sys.path.insert(0, str(work))
from ports import Family, S, states, lookup

f = Family(6)  # Octahedron: omit 01, 23, 45 from K6.
assert S == 15 and f.ng == 48

# Independent Burnside count, stratified by the number of type-1 blocks.
def burnside(f):
    totals = Counter()
    for p in permutations(range(f.k)):
        if not all({p[j] for j in f.N[i]} == set(f.N[p[i]]) for i in range(f.k)):
            continue
        unseen = set(range(f.k))
        poly = Counter({0: 1})
        while unseen:
            root = min(unseen)
            cycle = []
            i = root
            while i in unseen:
                unseen.remove(i)
                cycle.append(i)
                i = p[i]
            fixed = Counter()
            for s, (t, _) in enumerate(states):
                u = s
                for i in cycle:
                    transported = dict(zip((p[j] for j in f.N[i]), states[u][1]))
                    u = lookup[t, tuple(transported[j] for j in f.N[p[i]])]
                if u == s:
                    fixed[t * len(cycle)] += 1
            new = Counter()
            for h, n in poly.items():
                for j, m in fixed.items():
                    new[h+j] += n*m
            poly = new
        totals.update(poly)
    assert all(n % f.ng == 0 for n in totals.values())
    return [totals[h] // f.ng for h in range(f.k+1)]

expected = burnside(f)
print("Octahedral orbit counts predicted by Burnside:", expected, "total", sum(expected), flush=True)

checkpoint = work / "octahedron-progress.json"
if checkpoint.exists():
    last, counts, weights, dc, example = json.loads(checkpoint.read_text())
else:
    last, counts, weights, dc, example = -1, [0]*7, [0]*7, [0]*61, None

def save():
    temp = checkpoint.with_suffix(".tmp")
    temp.write_text(json.dumps([last, counts, weights, dc, example]))
    temp.replace(checkpoint)

t0 = time.monotonic()
done = sum(counts)
for z, wt in f.reps():
    if z <= last:
        continue
    word, info = f.solve(z)
    ss = f.digits(z)
    if word is None:
        cnf, proof = info
        (work / "octahedron-candidate.cnf").write_text(
            f"p cnf {4*f.n} {len(cnf)}\n" +
            "".join(" ".join(map(str, c))+" 0\n" for c in cnf))
        (work / "octahedron-candidate.drup").write_text("\n".join(proof)+"\n")
        adj = f.graph(ss)
        edges = [(i,j) for i,ns in enumerate(adj) for j in ns if i<j]
        (work / "octahedron-candidate.json").write_text(json.dumps([z, ss, edges]))
        print("Candidate awaiting independent proof check:", z, ss, edges,
              "clauses", len(cnf), "proof lines", len(proof), flush=True)
        break
    h = sum(states[s][0] for s in ss)
    counts[h] += 1
    weights[h] += wt
    dc[word.count("D")] += 1
    if h == 3 and example is None:
        example = [z, ss, info, " ".join(word[i:i+10] for i in range(0,60,10))]
    last = z
    done += 1
    if done % 10000 == 0:
        save()
        if done % 50000 == 0:
            print("SAT and witness-checked:", done, "elapsed", round(time.monotonic()-t0, 1), flush=True)
        if time.monotonic()-t0 > 250:
            print("Paused at checkpoint:", done, "of", sum(expected), "last representative", last, flush=True)
            break
else:
    save()
    assert counts == expected
    assert weights == [comb(6,h)*3**(6-h)*12**h for h in range(7)]
    assert sum(weights) == 15**6 and sum(dc) == sum(counts)
    print("Octahedron all SAT. Orbit counts by #type-1:", counts, "total", done)
    print("Labelled weights:", weights, "total", sum(weights))
    print("Witness D-counts (not minima):", [(d,n) for d,n in enumerate(dc) if n])
    print("Mixed example (code, states, clauses, colouring):", example)
print("Seconds:", round(time.monotonic()-t0, 2), flush=True)
```
