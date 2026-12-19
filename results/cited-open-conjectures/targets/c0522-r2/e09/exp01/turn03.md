```python
from itertools import combinations, product
from pathlib import Path
from tempfile import mkdtemp
import hashlib, json
from pysat.solvers import Glucose4

out = Path(mkdtemp(prefix="sat20-norect-", dir=".")).resolve()
F = [(1,1,7),(1,3,5),(3,3,3),(1,1,1,5),(1,1,3,3),
     (1,1,1,1,3),(1,1,1,1,1,1)]
cert = {"patterns": [], "twin_root_profiles": [], "triangle_root_profiles": []}

# Enumerate the actual punctured templates, allowing any additional
# intra-part edges in H. x and y are distinguished, so both orders count.
for f in F:
    part = [i for i,s in enumerate(f) for _ in range(s)]
    V = range(len(part))
    for i,j in product(range(len(f)), repeat=2):
        if i == j:
            continue
        x,y = part.index(i),part.index(j)
        adj = [set() for _ in V]
        for a,b in combinations(V,2):
            if part[a] != part[b] and {a,b} != {x,y}:
                adj[a].add(b); adj[b].add(a)
        if max(map(len,adj)) > 7:
            continue
        common = adj[x] & adj[y]
        tri = max(sum(b in adj[a] for a,b in combinations(D,2)) for D in adj)
        assert len(common) >= 2
        rec = dict(f=f,i=i,j=j,common=len(common),max_local_triangles=tri)
        if len(common) == 2:
            u,v = sorted(common)
            assert len(V)==8 and adj[u]==set(V)-{u} and adj[v]==set(V)-{v}
            # Thus u,v are adjacent closed twins of degree seven in H.
            # If x itself has an adjacent closed twin m, it sees u, so
            # m must occur among these eight vertices (u has no free slot).
            # y cannot see m. Test every surviving placement, including the
            # extra edges implied by x and m having equal closed neighborhoods.
            placements = []
            for m in set(V)-{x,y,u,v}:
                if y in adj[m]:
                    continue
                forced_x = (adj[x] | adj[m]) - {x,m}
                zset = forced_x - {u,v,y}
                assert zset and all(z in adj[u] & adj[v] for z in zset)
                placements.append([m,sorted(zset)])
            rec["mate_placements_and_third_neighbors"] = placements
        if tri < 4:
            assert f==(1,1,7) and len(common)==7 and adj[x]==adj[y]==common
        cert["patterns"].append(rec)
    rows = [r for r in cert["patterns"] if r["f"]==f]
    print(f, "eligible oriented part pairs",len(rows),
          "min common",min(r["common"] for r in rows),
          "min max local triangles",min(r["max_local_triangles"] for r in rows))

# Case A: a degree-seven adjacent closed-twin pair x,m exists.
# S=N(x)-{m} has six vertices. Take ANY 12 vertices T outside N[x];
# these exist at all three orders. Each y in T sees >=3 of S, or it
# sees exactly two, forming a degree-seven closed-twin pair u,v in S.
# The template enumeration above forces a third z in S adjacent to u,v.
# Different pairs used by these low columns are disjoint: closed-twin
# equality is transitive, and y sees its entire twin class if it sees u.
#
# For p such pairs, each of their 2p vertices spends at least four
# degrees on x,m,its mate,z, leaving <=3 in T. Other rows have <=5.
# Enumerate exactly the possible multiplicities of low columns per pair.
for p in range(4):
    for mult in product(range(1,4),repeat=p):
        low=sum(mult)
        demand=2*low+3*(12-low)
        capacity=3*(2*p)+5*(6-2*p)
        cert["twin_root_profiles"].append([p,list(mult),demand,capacity])
        assert demand>capacity
print("closed-twin root: profiles / minimum incidence deficit",
      len(cert["twin_root_profiles"]),
      min(d-c for _,_,d,c in cert["twin_root_profiles"]))

# Case B: no degree-seven adjacent closed twins. Every hole now needs
# >=3 common neighbors. At a root of degree d with t edges in its
# neighborhood the incidence capacity to nonneighbors is at most 6d-2t.
for n in (20,22,24):
    feasible=[]
    for d in range(8):
        for t in range(d*(d-1)//2+1):
            demand=3*(n-1-d); capacity=6*d-2*t
            cert["triangle_root_profiles"].append([n,d,t,demand,capacity])
            if demand<=capacity:
                feasible.append((d,t))
    print("order",n,"permitted (degree, edges inside neighborhood)",feasible)
    assert all(t<4 for d,t in feasible)

# The only remaining witness type is (1,1,7), with xy between its
# singletons: x and y have identical seven-neighborhoods in H. Fix x.
# For any z adjacent to x, z must see x AND every nonneighbor of x.
# Record a finite-domain CNF refutation, using the incidence bounds as
# arithmetic lemmas. Every candidate must choose a root case; in case B
# it either uses a non-(1,1,7) witness somewhere, or exclusively (1,1,7).
# Each eliminated profile is retained with the integers that refute it.
for n in (20,22,24):
    forced_degree_at_z=1+(n-1-7)
    assert forced_degree_at_z>7
    clauses=[]; explanations=[]; nextvar=0
    def var():
        global nextvar
        nextvar+=1
        return nextvar
    a,b,c=var(),var(),var()
    clauses.append([a,b,c])
    def branch(root,rows):
        opts=[]
        for explanation in rows:
            v=var(); opts.append(v); explanations.append([v,explanation])
            clauses.append([-v])
        clauses.append([-root]+opts)
    branch(a,cert["twin_root_profiles"])
    # Plant a root attaining >=4 local triangles in a non-(1,1,7)
    # punctured template. Every degree/triangle count at it is impossible.
    branch(b,[row for row in cert["triangle_root_profiles"] if row[0]==n and row[2]>=4])
    branch(c,[[n,"all holes have the same neighborhood as their endpoint",
               forced_degree_at_z,7]])
    # Store and check the explicit RUP refutation. Unit propagation at
    # level zero suffices for the compressed case-split formula.
    with Glucose4(bootstrap_with=clauses) as solver:
        assert not solver.solve()
    assignment={}
    while True:
        old=len(assignment); conflict=False
        for clause in clauses:
            if any(assignment.get(abs(l))==(l>0) for l in clause):
                continue
            free=[l for l in clause if abs(l) not in assignment]
            if not free:
                conflict=True; break
            if len(free)==1:
                l=free[0]; assignment[abs(l)]=l>0
        if conflict: break
        assert len(assignment)>old
    (out/f"{n}.cnf").write_text(f"p cnf {nextvar} {len(clauses)}\n"+
        "".join(" ".join(map(str,row))+" 0\n" for row in clauses))
    (out/f"{n}.drup").write_text("0\n")
    cert[f"case_labels_{n}"]=explanations
    print("no-rectangle branch",n,"UNSAT, root-propagation proof checked;",
          "all-false-twin forced degree",forced_degree_at_z)
p=out/"arithmetic-and-templates.json"
p.write_text(json.dumps(cert,sort_keys=True,separators=(",",":"))+"\n")
print("retained",out,"arithmetic certificate SHA256",hashlib.sha256(p.read_bytes()).hexdigest())
print("Earlier branch artifacts available here:",
      sorted(str(p) for p in Path(".").glob("sat20-k*/*") if p.name in ("search.py","instance.cnf.gz")))
```
