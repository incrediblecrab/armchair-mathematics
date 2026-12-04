```python
from pathlib import Path
from collections import Counter
import itertools, json, os, re, tempfile
from pysat.solvers import Solver

root = Path.cwd()
print("cwd:", root)
for d, dirs, names in os.walk(root):
    rel = Path(d).relative_to(root)
    dirs[:] = sorted(x for x in dirs if not x.startswith(".") and len(rel.parts) < 3)
    print("directory", str(rel), "files", len(names), "subdirs", dirs[:30])
    selected = sorted(names, key=lambda x: (not bool(re.search(r"shore|relat|3port|three|triang|catalog|cache", x, re.I)), x))
    print([(x, (Path(d)/x).stat().st_size) for x in selected[:45]])

work = Path(tempfile.mkdtemp(prefix="gp7mixed-", dir=root))
print("work:", work)

# A cut vertex leaves three port vertices and three independent exterior
# colour variables. Encode equal colours as an equivalence relation.
def residual(deleted, four):
    adj = [set() for _ in range(14)]
    for i in range(7):
        for a,b in [(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)]:
            adj[a].add(b); adj[b].add(a)
    ports = sorted(adj[deleted])
    vs = [v for v in range(14) if v != deleted]
    rename = {v:i for i,v in enumerate(vs)}
    n = len(vs)+3
    pairs = list(itertools.combinations(range(n),2))
    var = {p:i+1 for i,p in enumerate(pairs)}
    def eq(i,j): return var[tuple(sorted((i,j)))]
    clauses = []
    for i,j,k in itertools.combinations(range(n),3):
        a,b,c = eq(i,j),eq(j,k),eq(i,k)
        clauses.extend(([-a,-b,c],[-a,-c,b],[-b,-c,a]))
    for v in vs:
        i = rename[v]
        ns = [rename[w] if w != deleted else len(vs)+ports.index(v) for w in sorted(adj[v])]
        for j in ns:
            clauses.append([-eq(i,j)])
        a,b,c = [eq(j,k) for j,k in itertools.combinations(ns,2)]
        clauses.extend(([a,b,c],[-a,-b]))
    if four:
        # Representatives choose one of four labels; equalities agree exactly.
        def x(i,c): return len(pairs)+1+4*i+c
        for i in range(n):
            clauses.append([x(i,c) for c in range(4)])
            for a,b in itertools.combinations(range(4),2):
                clauses.append([-x(i,a),-x(i,b)])
        for (i,j),e in var.items():
            for c in range(4):
                clauses.extend(([-x(i,c),-x(j,c),e],[-e,-x(i,c),x(j,c)]))
    boundary = [i for h,v in enumerate(ports) for i in (rename[v],len(vs)+h)]
    bp = list(itertools.combinations(range(6),2))
    states = []
    with Solver(name="g4", bootstrap_with=clauses) as s:
        for t in itertools.product(range(6),repeat=6):
            if t[0] or any(t[i] > 1+max(t[:i]) for i in range(1,6)): continue
            if any(t[i] == t[i+1] for i in (0,2,4)) or (four and max(t)>=4): continue
            pins = [eq(boundary[i],boundary[j])*(1 if t[i]==t[j] else -1) for i,j in bp]
            if s.solve(assumptions=pins): states.append("".join(map(str,t)))
    return ports, sorted(states)

out = {}
for v in [0,7]:
    p,f = residual(v, True)
    _,u = residual(v, False)
    assert set(f) <= set(u)
    out[v] = dict(ports=p, four=f, unrestricted=u)
    # Restoring the bare vertex requires all exterior colours equal and
    # precisely two port colours.
    restored = [t for t in u if len(set(t[1::2]))==1 and len(set(t[::2]))==2]
    print("cut", v, "ports", p, "four", len(f), "unrestricted", len(u),
          "extra states by palette", sorted(Counter(len(set(t)) for t in set(u)-set(f)).items()),
          "bare-restoration states", restored)
(work/"gp_residual.json").write_text(json.dumps(out))
```
