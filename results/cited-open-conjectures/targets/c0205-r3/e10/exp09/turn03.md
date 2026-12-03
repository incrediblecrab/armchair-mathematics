```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import time, random

src = Path("sharedroot_21_search.py").read_text()
src = src.replace("assert True not in cut", "assert all(h is not True for h in cut)")
src = src.replace("signs=True,solver=", "cuts=True,branch=True,disjoint=True,solver=")
src = src.replace("for e in E:\n            a,b=orbit(*e)",
                  "for e in (E if cuts else ()):\n            a,b=orbit(*e)")
src = src.replace("                bound(L,n,'lo'); bound(L,19-",
                  "                if not branch: continue\n                bound(L,n,'lo'); bound(L,19-")
src = src.replace("for a,b in combinations(heavy,2):",
                  "for a,b in combinations(heavy if cuts and disjoint else (),2):")
assert "if not branch: continue" in src and "for e in (E if cuts else ())" in src
exec(src)
L = shapes()
order = list(range(len(L)))
random.Random(31021).shuffle(order)
start = time.monotonic()

V = (1 << 21)-1
deletions = [sum(1 << v for v in S) for k in range(3) for S in combinations(range(21), k)]
def reach(rows, x, allowed):
    todo = seen = 1 << x
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def independent_certificate(G):
    out, inc = [0]*21, [0]*21
    for x,y in G:
        assert x != y and not out[x] & (1<<y)
        out[x] |= 1<<y
        inc[y] |= 1<<x
    assert Counter((a.bit_count(),b.bit_count()) for a,b in zip(out,inc)) == {
        (3,4):10, (4,3):10, (6,6):1}
    for S in deletions:
        allowed = V ^ S
        x = (allowed & -allowed).bit_length()-1
        assert reach(out,x,allowed) == reach(inc,x,allowed) == allowed
    wit = {}
    for x,y in G:
        out[x] ^= 1<<y
        for S in deletions:
            if S & ((1<<x)|(1<<y)): continue
            U = reach(out,x,V^S)
            if not (U >> y & 1):
                wit[x,y] = (U,S)
                break
        out[x] ^= 1<<y
    return out, wit

def test(j, flags, budget):
    m = Model(L[j][3], **flags)
    ncuts = 0
    while True:
        used = m.s.accum_stats()['conflicts']
        if used >= budget:
            result = None
            break
        m.s.conf_budget(budget-used)
        result = m.s.solve_limited()
        if result is not True or m.separate(): break
        ncuts += 1
    graph = m.graph() if result is True else None
    m.s.delete()
    return result, ncuts, graph

# A positive control exercises the signing variables, degrees, and connectivity
# separator before the model is used to exclude any shape.
for j in order[:12]:
    r, ncuts, graph = test(j, dict(cuts=False), 3000)
    if r is True:
        rows, w = independent_certificate(graph)
        print("control shape",j,"passed",len(deletions),"deletions; critical arcs",
              len(w),"of",len(graph),"rows",rows,flush=True)
        break

for name, flags, budget in [
    ('full', {}, 15000),
    ('cuts-only', dict(branch=False,disjoint=False), 1200),
    ('cuts-and-disjointness', dict(branch=False), 2000),
]:
    counts = Counter()
    cuts = 0
    unknown = []
    for j in order:
        if time.monotonic()-start > 254:
            break
        r,ncuts,graph = test(j, flags, budget)
        counts[L[j][0], str(r)] += 1
        cuts += ncuts
        if r is None: unknown.append(j)
        if r is True:
            rows, w = independent_certificate(graph)
            print("SAT shape",j,"rows",rows,"witnesses (arc:(U,S) masks)",w,flush=True)
            assert len(w) == len(graph)
            raise SystemExit
    print(name, "by larger component ordinary-base size and result", sorted(counts.items()),
          "lazy cuts",cuts,"unknown",len(unknown),"first unknown",unknown[:12],
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start > 254: break
```
