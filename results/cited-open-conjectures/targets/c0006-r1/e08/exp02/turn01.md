```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mc5-ap7-"))
script = work / "experiment.py"
script.write_text(r'''
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from time import monotonic
import gzip
from pysat.solvers import Glucose4, Minisat22

V = range(27)
pairs = list(combinations(V, 2))
E = {p: i for i, p in enumerate(pairs, 1)}
root = Path(__file__).parent

def build(sizes):
    assert len(sizes) == 3 and sum(sizes) == 27
    blocks, start = [], 0
    for m in sizes:
        blocks.append(range(start, start + m))
        start += m
    A, B, C = blocks
    F, aux = [], {}
    def flag(*key):
        if key not in aux:
            aux[key] = 352 + len(aux)
        return aux[key]
    S = [flag("source", i) for i in V]
    for block in blocks:
        F.extend(([S[block[0]]], [-S[block[-1]]]))
        for i,j in combinations(block, 2):
            F.extend(([-E[i,j], S[i]], [-E[i,j], -S[j]]))
        for i,j,k in combinations(block, 3):
            F.append([-E[i,j], -E[j,k]])

        # A word is impossible if its compulsory blue edges already form AP7.
        # First=source and last=sink cost no generality, even for isolated vertices.
        m = len(block)
        paths = [[(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)]
                 for a,b,c,d,e,f,g in combinations(range(m), 7)]
        good = []
        for w in range(1 << (m-2)):
            word = (w << 1) | 1
            if all(any((word >> i) & 1 and not ((word >> j) & 1)
                       for i,j in path) for path in paths):
                good.append(w)
        # Exclude precisely the minimal unsupported partial words.
        projection = [{w & mask for w in good} for mask in range(1 << (m-2))]
        before = len(F)
        for mask, supported in enumerate(projection):
            indices = [h for h in range(m-2) if mask >> h & 1]
            v = mask
            while True:
                if v not in supported and all(
                    (v & ~(1 << h)) in projection[mask ^ (1 << h)] for h in indices
                ):
                    F.append([(-1 if v >> h & 1 else 1)*S[block[h+1]]
                              for h in indices])
                if v == 0:
                    break
                v = (v-1) & mask
        print("interval", m, "admissible endpoint-normalized words", len(good),
              "/", 1 << (m-2), "minimal word blockers", len(F)-before, flush=True)

    red = 0
    for a,b,c,d,e in combinations(V, 5):
        if a in A and c in B and e in C and b not in C and d not in A:
            if b in B and d in B:
                continue
            F.append([-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[a,e]])
            red += 1
    expected = sum(len(X)*(len(Y)*(len(Y)-1)//2)*(len(Z)*(len(Z)-1)//2)
                   for X,Y,Z in [(A,B,C),(B,A,C),(C,A,B)])
    assert red == expected

    # Redundant factored form of the same closing-edge obstruction.
    for X,Y in [(A,B),(B,C)]:
        for i in X:
            for j in Y:
                for h in range(i+1,j):
                    F.append([-E[i,h],-E[h,j],flag("two",i,j)])
    for a in A:
        for c in B:
            for e in C:
                F.append([-flag("two",a,c),-flag("two",c,e),-E[a,e]])

    # Split a,g,b,f,c,e,d at f. Outer and inner witnesses can be
    # combined exactly when b<c, since their other inequalities are strict.
    for b in range(1,22):
        for g in range(b+5,27):
            for a in range(b):
                F.append([E[a,g],E[b,g],flag("agb",b,g)])
            for f in range(b+4,g):
                F.append([-flag("agb",b,g),E[b,f],flag("agbf",b,f)])
    for c in range(2,23):
        for e in range(c+2,25):
            for d in range(c+1,e):
                F.append([E[c,e],E[d,e],flag("ced",c,e)])
            for f in range(e+1,26):
                F.append([-flag("ced",c,e),E[c,f],flag("fced",c,f)])
    for f in range(5,26):
        for b in range(1,f-3):
            for c in range(b+1,f-2):
                F.append([-flag("agbf",b,f),-flag("fced",c,f)])

    # Direct short-span path clauses strengthen propagation, not the restriction.
    for a in range(21):
        for b,c,d,e,f,g in combinations(range(a+1,min(27,a+11)),6):
            F.append([E[a,g],E[b,g],E[b,f],E[c,f],E[c,e],E[d,e]])
    return F, 351+len(aux), red

def line(cl):
    return (" ".join(map(str, (*cl,0))) + "\n").encode()

def check_unsat(F, proof_path):
    digest, n = sha256(), 0
    with Minisat22() as checker:
        for cl in F:
            if not checker.add_clause(cl, no_return=False):
                digest.update(b"0\n")
                return n, digest.hexdigest()
        with gzip.open(proof_path, "rt") as proof:
            for raw in proof:
                if raw.startswith("d"):
                    continue  # Retaining previously verified consequences is sound.
                values = list(map(int,raw.split()))
                assert values and values[-1] == 0
                cl = values[:-1]
                ok, _ = checker.propagate(assumptions=[-x for x in cl])
                if ok:
                    raise ValueError(f"non-RUP addition {n+1}: {cl}")
                digest.update(line(cl))
                if not cl:
                    return n, digest.hexdigest()
                n += 1
                if not checker.add_clause(cl, no_return=False):
                    digest.update(b"0\n")
                    return n, digest.hexdigest()
    raise ValueError("proof ended without a checked contradiction")

def run(sizes):
    t = monotonic()
    F, nv, red = build(sizes)
    digest = sha256(f"p cnf {nv} {len(F)}\n".encode())
    for cl in F:
        digest.update(line(cl))
    print("instance", sizes, "variables", nv, "clauses", len(F),
          "red perimeters", red, "DIMACS SHA256", digest.hexdigest(), flush=True)
    with Glucose4(bootstrap_with=F, with_proof=True) as solver:
        sat = solver.solve()
        print("SAT" if sat else "UNSAT", sizes, solver.accum_stats(),
              "seconds", round(monotonic()-t,2), flush=True)
        if sat:
            pos = {v for v in solver.get_model() if v > 0}
            bits = "".join("1" if E[p] in pos else "0" for p in pairs)
            print("lexicographic edge bits, 1=red:", bits, flush=True)
            red_edges = {p for p,bit in zip(pairs,bits) if bit == "1"}
            nr = nb = rtotal = btotal = 0
            for v in combinations(V,5):
                rtotal += 1
                nr += all(tuple(sorted(p)) in red_edges
                          for p in zip(v, v[1:]+v[:1]))
            for v in combinations(V,7):
                btotal += 1
                walk = [v[0],v[6],v[1],v[5],v[2],v[4],v[3]]
                nb += all(tuple(sorted(p)) not in red_edges
                          for p in zip(walk,walk[1:]))
            print("independent red and blue counts:", nr, rtotal, nb, btotal, flush=True)
            assert (nr,rtotal,nb,btotal) == (0,80730,0,888030)
            return
        proof = solver.get_proof()
    path = root / ("-".join(map(str,sizes)) + ".proof.gz")
    with gzip.open(path,"wt",compresslevel=1) as out:
        for s in proof:
            out.write(s + "\n")
    del proof
    print("proof saved", path, flush=True)
    print("RUP verified (nonempty additions, SHA256 including empty):",
          check_unsat(F,path), flush=True)
''')
print("Reusable experiment:", script, flush=True)
import runpy
runpy.run_path(str(script))["run"]((9,9,9))
```
