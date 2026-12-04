```python
import base64, itertools, subprocess, tempfile, time, zlib
from pathlib import Path
from pysat.solvers import Solver

packed = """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"""
src = zlib.decompress(base64.b64decode(packed)).decode()

def certify(output):
    rows = output.splitlines()
    rec = bytes.fromhex(next(x[7:] for x in rows if x.startswith("RECORD ")))
    _, n, _, deleted, u, _ = next(x for x in rows if x.startswith("UNSAT ")).split()
    n, deleted, u = map(int, (n, deleted, u))
    rot = []
    pos = 0
    while pos < len(rec):
        k = rec[pos]
        rot.append(list(rec[pos+1:pos+1+k]))
        pos += 1+k
    assert len(rot) == n
    labels = sorted(set(range(n)) - {deleted})
    adj = [{labels.index(w) for w in rot[v] if w != deleted} for v in labels]
    faces = [f for f in itertools.combinations(range(n-1), 3)
             if all(y in adj[x] for x,y in itertools.combinations(f,2))]
    marks = [f for f in faces if not any((u>>x)&1 for x in f)]
    emitted = next(x for x in rows if x.startswith("MARK")).split()[1:]
    assert sorted(map(int,emitted)) == sorted(sum(1<<x for x in f) for f in marks)
    for f in marks:
        t = len(adj)
        adj.append(set(f))
        for x in f:
            adj[x].add(t)
    # Independent SAT instance directly on the full graph. The three
    # nonzero linear forms on two bits must all vary in each neighborhood.
    with Solver(name="g4") as s:
        for i in range(len(adj)):
            abc = [3*i+j for j in (1,2,3)]
            for a,b in itertools.product(range(2),repeat=2):
                wrong = (a,b,1^(a^b))
                s.add_clause([(-v if t else v) for v,t in zip(abc,wrong)])
        for ns in adj:
            assert len(ns) >= 3
            for j in (1,2,3):
                row = [3*v+j for v in ns]
                s.add_clause(row)
                s.add_clause([-i for i in row])
        assert not s.solve(), "core UNSAT contradicted on the reconstructed graph"
    print("CERTIFIED ZERO", "parent rotation", rot, "deleted", deleted,
          "marked parent triples", [tuple(labels[x] for x in f) for f in marks],
          "full vertices", len(adj), flush=True)

start = time.monotonic()
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"a.cc").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","a.cc","-o","a"],cwd=p,check=True)
    for n in (17,18):
        budget = int(274-(time.monotonic()-start))
        if budget < 50:
            break
        res = subprocess.run(["./a",str(n),"0","2000000",str(budget)],cwd=p,
                             capture_output=True,text=True,timeout=budget+8)
        print(res.stdout, res.stderr, sep="", end="", flush=True)
        if res.returncode == 99:
            certify(res.stdout)
            break
        res.check_returncode()
        import re
        m = re.search(r"interval=\[0,(\d+)\) total=(\d+)",res.stdout)
        if m is None or m[1] != m[2]:
            break
```
