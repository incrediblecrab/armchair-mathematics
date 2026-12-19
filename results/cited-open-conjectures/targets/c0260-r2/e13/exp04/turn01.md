```python
import hashlib
import itertools
import random
import shutil
import subprocess
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3

start = time.monotonic()
rng = random.Random(261122254)
geng = shutil.which("geng") or shutil.which("nauty-geng")
print("tools:", {x: shutil.which(x) for x in
                 ("geng", "nauty-geng", "genreg", "labelg", "drat-trim", "g++")}, flush=True)

def norm(E):
    return tuple(sorted((min(a, b), max(a, b)) for a, b in E))

def adj(n, E):
    A = [[] for _ in range(n)]
    for a, b in E:
        A[a].append(b)
        A[b].append(a)
    return A

def root(n, E):
    return next(i for i, t in enumerate(adj(n, E)) if len(t) == 2)

try:
    import pynauty
    def key(n, E):
        A = adj(n, E)
        return pynauty.certificate(pynauty.Graph(n, adjacency_dict=dict(enumerate(A))))
    backend = "pynauty"
except ImportError:
    try:
        from rdkit import Chem
        def key(n, E):
            m = Chem.RWMol()
            for _ in range(n):
                m.AddAtom(Chem.Atom(6))
            for a, b in E:
                m.AddBond(a, b, Chem.BondType.SINGLE)
            m.UpdatePropertyCache()
            return Chem.MolToSmiles(m, canonical=True)
        backend = "canonical SMILES"
    except ImportError:
        def key(n, E):
            A = adj(n, E)
            def visit(P):
                while True:
                    col = {v: i for i, vs in enumerate(P) for v in vs}
                    Q = []
                    for vs in P:
                        groups = {}
                        for v in vs:
                            sig = tuple(sorted(col[u] for u in A[v]))
                            groups.setdefault(sig, []).append(v)
                        Q.extend(groups[s] for s in sorted(groups))
                    if len(Q) == len(P):
                        break
                    P = Q
                choices = [(len(vs), i) for i, vs in enumerate(P) if len(vs) > 1]
                if not choices:
                    return norm((col[a], col[b]) for a, b in E)
                _, i = min(choices)
                vs = P[i]
                return min(visit(P[:i] + [[v], [u for u in vs if u != v]] + P[i+1:])
                           for v in vs)
            return visit([list(range(n))])
        backend = "exact individualization/refinement"
print("isomorphism:", backend, flush=True)

def subdivide(n, E, e):
    a, b = e
    return norm([f for f in E if f != e] + [(a, n), (b, n)])

def join(i, E, j, F):
    return norm(list(E) + [(i+a, i+b) for a, b in F] +
                [(root(i, E), i+root(j, F))])

def triangle_root(n, E):
    r = root(n, E)
    a, b = adj(n, E)[r]
    return norm([e for e in E if r not in e] +
                [(r,n), (r,n+1), (n,n+1), (a,n), (b,n+1)])

def diamond_root(n, E):
    w = root(n, E)
    z, x, y, r = range(n, n+4)
    return norm(list(E) + [(w,z), (z,x), (z,y), (x,y), (r,x), (r,y)])

C, B = {}, {}

def candidates(n):
    if n == 4:
        yield tuple(itertools.combinations(range(4), 2))
    elif n % 2:
        for E in C.get(n-1, ()):
            for e in E:
                yield subdivide(n-1, E, e)
        for E in B.get(n-2, ()):
            yield triangle_root(n-2, E)
        for E in B.get(n-4, ()):
            yield diamond_root(n-4, E)
    else:
        for E in C.get(n-2, ()):
            x, y = n-2, n-1
            for (a,b), (c,d) in itertools.combinations(E, 2):
                if len({a,b,c,d}) == 4:
                    yield norm([e for e in E if e not in ((a,b),(c,d))] +
                               [(a,x),(b,x),(c,y),(d,y),(x,y)])
            for v, (a,b,c) in enumerate(adj(n-2, E)):
                yield norm([e for e in E if v not in e] +
                           [(v,a),(x,b),(y,c),(v,x),(x,y),(y,v)])
        for E in B.get(n-3, ()):
            r = root(n-3, E)
            a, b = adj(n-3, E)[r]
            p, x, y = n-3, n-2, n-1
            yield norm([e for e in E if r not in e] +
                       [(r,a),(p,b),(r,x),(r,y),(p,x),(p,y),(x,y)])
        for E in B.get(n-5, ()):
            for F in B.get(5, ()):
                yield join(n-5, E, 5, F)

def census(n):
    if geng:
        m = (3*n-1)//2
        with subprocess.Popen([geng, "-cq", "-d2", "-D3", str(n), f"{m}:{m}"],
                              stdout=subprocess.PIPE) as p:
            try:
                for line in p.stdout:
                    yield norm(nx.from_graph6_bytes(line.strip()).edges())
            finally:
                if p.poll() is None and time.monotonic()-start > 255:
                    p.terminate()
            if p.wait() != 0:
                raise RuntimeError("geng did not finish")
    else:
        found = {}
        for E in candidates(n):
            if time.monotonic()-start > 255:
                raise TimeoutError
            k = key(n, E)
            if k not in found:
                found[k] = E
                yield E
        (B if n % 2 else C)[n] = list(found.values())

def formula(n, E, fixed=None):
    incident = [set() for _ in range(n)]
    for i, (a,b) in enumerate(E):
        incident[a].add(i)
        incident[b].add(i)
    line = [(incident[a] | incident[b]) - {i} for i,(a,b) in enumerate(E)]
    clauses = []
    for i, N in enumerate(line):
        row = list(range(6*i+1, 6*i+7))
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in itertools.combinations(row, 2))
        D = N.union(*(line[j] for j in N))
        for j in D:
            if j > i:
                for c in range(0 if j in N else 2, 6):
                    clauses.append([-row[c], -(6*j+c+1)])
    if fixed is not None:
        i,c = fixed
        clauses.append([6*i+c+1])
    return clauses

def verify(E, word):
    for c in range(6):
        F = {e for e,k in zip(E,word) if k == c}
        V = {v for e in F for v in e}
        assert len(V) == 2*len(F)
        if c >= 2:
            assert {e for e in E if e[0] in V and e[1] in V} == F

def check(n, E):
    r = root(n, E)
    H = norm(list(E) + [(r,n)])
    i = H.index((r,n))
    with Glucose3(bootstrap_with=formula(n+1,H,(i,2))) as s:
        if s.solve():
            pos = {k for k in s.get_model() if k > 0}
            word = tuple(next(c for c in range(6) if 6*j+c+1 in pos)
                         for j in range(len(H)))
            assert word[i] == 2
            verify(H,word)
            return word
    print("FAILED STUB:", n, "root", r, "edges", E, flush=True)
    hub = 3*n
    F = norm([(k*n+a,k*n+b) for k in range(3) for a,b in E] +
             [(k*n+r,hub) for k in range(3)])
    cnf = formula(hub+1,F)
    with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
        ans = s.solve()
        print("unrestricted hub:", hub+1, "vertices;", len(F), "edges;",
              len(cnf), "clauses; SAT =", ans, flush=True)
        assert not ans
        proof = s.get_proof() or []
    from pysat.solvers import Minisat22
    with Minisat22(bootstrap_with=cnf) as v:
        steps = 0
        for line in list(proof) + ["0"]:
            if line.startswith("d"):
                continue
            cl = list(map(int,line.split()))
            assert cl.pop() == 0
            ok, _ = v.propagate(assumptions=[-x for x in cl])
            assert not ok, ("not RUP", steps, cl)
            v.add_clause(cl)
            steps += 1
    print("independently checked hub RUP steps:", steps, flush=True)
    raise SystemExit

def profile(n,E):
    A = adj(n,E)
    r = next(v for v in range(n) if len(A[v]) == 2)
    a,b = A[r]
    G = nx.Graph()
    G.add_edges_from(E)
    assert len(E) == len(set(E)) == (3*n-1)//2 and nx.is_connected(G)
    assert sorted(map(len,A)) == [2] + [3]*(n-1)
    return (int(b in A[a]), int(nx.has_bridges(G)))

def raw(n):
    stubs = [v for v in range(n) for _ in range(2 if v == 0 else 3)]
    while True:
        rng.shuffle(stubs)
        E = norm(zip(stubs[::2],stubs[1::2]))
        if any(a == b for a,b in E) or len(set(E)) != len(E):
            continue
        G = nx.Graph()
        G.add_edges_from(E)
        if nx.is_connected(G):
            return E

seen_sample = {}
for n in range(15,24,2):
    seen = seen_sample[n] = set()
    counts = Counter()
    digest = hashlib.sha256()
    for mode in ("general","triangle","diamond","internal-bridge"):
        for _ in range(48):
            if mode == "general":
                E = raw(n)
            elif mode == "triangle":
                E = triangle_root(n-2,raw(n-2))
            elif mode == "diamond":
                E = diamond_root(n-4,raw(n-4))
            else:
                i = rng.choice(list(range(5,n-5,2)))
                j = n-1-i
                base = join(i,raw(i),j,raw(j))
                E = subdivide(n-1,base,rng.choice(base))
            k = key(n,E)
            if k in seen:
                continue
            seen.add(k)
            typ = profile(n,E)
            word = check(n,E)
            counts[typ] += 1
            digest.update(repr((E,word)).encode()+b"\n")
            if n == 23 and typ == (1,1) and counts[typ] == 1:
                print("order-23 bridge + triangle witness: root",root(n,E),
                      "lobe",E,"colors on lexicographically sorted stubbed edges",
                      "".join(map(str,word)),flush=True)
    print("sample",n,"checked by (root triangle, internal bridge)",sorted(counts.items()),
          "sha256",digest.hexdigest(),flush=True)

for n in range(4,16):
    if geng and n % 2 == 0:
        continue
    counts = Counter()
    digest = hashlib.sha256()
    total = 0
    try:
        for E in census(n):
            if time.monotonic()-start > 255:
                raise TimeoutError
            total += 1
            if n % 2 == 0:
                continue
            typ = profile(n,E)
            if n <= 9 and not typ[1]:
                counts["prior one-stub block"] += 1
            elif n in seen_sample and key(n,E) in seen_sample[n]:
                counts["already checked in sample"] += 1
            else:
                word = check(n,E)
                counts[str(typ)] += 1
                digest.update(repr((E,word)).encode()+b"\n")
    except TimeoutError:
        print("PARTIAL order",n,total,dict(counts),flush=True)
        break
    if n % 2:
        print("COMPLETE order",n,"rooted classes",total,dict(counts),
              "new witness digest",digest.hexdigest(),flush=True)
    else:
        known = {4:1,6:2,8:5,10:19,12:85,14:509}
        assert total == known[n], (n,total,known[n])
        print("base order",n,total,flush=True)
print("seconds",round(time.monotonic()-start,2),flush=True)
```
