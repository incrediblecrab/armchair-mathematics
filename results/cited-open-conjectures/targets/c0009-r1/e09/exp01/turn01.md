```python
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import shutil, subprocess, sys, tempfile

work = Path(tempfile.mkdtemp(prefix="p10_outer_", dir=".")).resolve()
print("Artifacts:", work, flush=True)
print("Proof checkers:", {s: shutil.which(s) for s in ("drat-trim", "gratgen")}, flush=True)

program = r'''
from itertools import combinations
from pathlib import Path
import hashlib, json, sys, time
from pysat.solvers import Solver

def encode(case):
    V = range(1, 21)
    E = {p: t for t, p in enumerate(combinations(V, 2), 1)}
    clauses = [[-E[i,j], -E[j,h], -E[i,h]] for i,j,h in combinations(V, 3)]
    D, F = {}, {}
    top = len(E)
    for k in range(2, 10):
        for span in range(k - 1, 20):
            for i in range(1, 21 - span):
                j = i + span
                e = E[i,j]
                d, f = top + 1, top + 2
                top += 2
                D[k,i,j], F[k,i,j] = d, f
                # D starts at i in [i,j]; F starts at j in [i,j].
                if span >= k:
                    clauses.extend(([-D[k,i,j-1], d], [-F[k,i+1,j], f]))
                if k == 2:
                    clauses.extend(([e, d], [e, f]))
                else:
                    clauses.extend(([e, -F[k-1,i+1,j], d], [e, -D[k-1,i,j-1], f]))
                    clauses.extend(([-d, D[k-1,i,j]], [-f, F[k-1,i,j]]))
    for (i,j), e in E.items():
        if j-i >= 9:
            clauses.extend(([e, -F[9,i+1,j]], [e, -D[9,i,j-1]]))
    k = 9 if case == "blue" else 8
    ds = {i: D[k,i,20] for i in V if 21-i >= k}
    fs = {j: F[k,1,j] for j in V if j >= k}
    for S in (ds, fs):
        for i,j in combinations(S, 2):
            clauses.append([-S[i], -S[j], -E[i,j]])
    if case == "blue":
        clauses.extend([-ds[i], -fs[i]] for i in sorted(ds.keys() & fs.keys()))
    return top, clauses, E

def witnesses(vertices, k, blue):
    order = [t//2 if t%2 == 0 else k-1-t//2 for t in range(k)]
    orders = (order, [k-1-i for i in order])
    pairs = [[tuple(sorted((i,j))) for i,j in zip(p,p[1:])] for p in orders]
    for S in combinations(vertices, k):
        for r, edges in enumerate(pairs):
            if all((S[i], S[j]) not in blue for i,j in edges):
                yield r, S

def recount(case, E, model):
    yes = set(x for x in model if x > 0)
    middle = {p for p,x in E.items() if x in yes}
    k = 9 if case == "blue" else 8
    ds, fs = set(), set()
    for r,S in witnesses(range(1,21), k, middle):
        if r == 0:
            ds.add(S[0])
        else:
            fs.add(S[-1])
    assert not any(witnesses(range(1,21), 10, middle))
    assert all(p not in middle for X in (ds,fs) for p in combinations(sorted(X),2))
    blue = middle | {(0,i) for i in fs} | {(i,21) for i in ds}
    if case == "blue":
        assert ds.isdisjoint(fs)
        blue.add((0,21))
    counts, first = [0,0], [None,None]
    for r,S in witnesses(range(22), 10, blue):
        counts[r] += 1
        if first[r] is None:
            first[r] = S
    triangles = sum((i,j) in blue and (j,h) in blue and (i,h) in blue
                    for i,j,h in combinations(range(22),3))
    bits = ''.join('1' if p in blue else '0' for p in combinations(range(22),2))
    result = dict(case=case, D=sorted(ds), F=sorted(fs), counts=counts+[triangles],
                  first_red_subsets=first, blue_bits_lex=bits)
    Path(case+".model.json").write_text(json.dumps(result))
    print(result, flush=True)

def run(case):
    n, C, E = encode(case)
    path = Path(case+".cnf")
    with path.open("w") as out:
        print("p cnf", n, len(C), file=out)
        for c in C:
            print(*c, 0, file=out)
    print(case, "variables", n, "clauses", len(C), "CNF sha256",
          hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
    t = time.monotonic()
    with Solver(name="g4", bootstrap_with=C, with_proof=True) as s:
        s.conf_budget(300000)
        answer = s.solve_limited()
        print(case, {True:"SAT", False:"UNSAT (unchecked)", None:"UNKNOWN"}[answer],
              s.accum_stats(), "seconds", round(time.monotonic()-t,2), flush=True)
        if answer is True:
            recount(case, E, s.get_model())
        elif answer is False:
            proof = Path(case+".drup")
            with proof.open("w") as out:
                for line in s.get_proof():
                    print(line, file=out)
            with proof.open("rb") as src:
                print(case, "proof bytes", proof.stat().st_size, "sha256",
                      hashlib.file_digest(src,"sha256").hexdigest(), flush=True)

if __name__ == "__main__":
    run(sys.argv[1])
'''
(work/"outer.py").write_text(program)

def trial(case):
    try:
        p = subprocess.run([sys.executable, "-u", "outer.py", case], cwd=work,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=215)
        return p.stdout.decode() + ("exit %d" % p.returncode)
    except subprocess.TimeoutExpired as e:
        return (e.stdout or b"").decode() + case + " wall limit; UNKNOWN"

with ThreadPoolExecutor(max_workers=2) as pool:
    for output in pool.map(trial, ("red","blue")):
        print(output, flush=True)
```
