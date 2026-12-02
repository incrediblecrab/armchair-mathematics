```python
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re
import shutil
import subprocess
import networkx as nx
from pysat.solvers import Solver

# Check the public system package index for a named-graph catalogue, including
# non-Python data and compressed documentation. Do not query the network.
if shutil.which("dpkg-query"):
    packages = subprocess.check_output(
        ["dpkg-query", "-W", "-f=${binary:Package}\n"], text=True
    ).splitlines()
    relevant = [p for p in packages if re.search(
        r"sagemath|nauty|igraph|graphviz|graph-theory|graph-data|plantri|"
        r"pynauty|tkz-|gap-grape|gap-digraphs|mathics|combinatorica|polymake", p, re.I)]
    print("public graph packages", relevant)
    if relevant:
        paths = subprocess.check_output(["dpkg-query", "-L", *relevant], text=True).splitlines()
        print("catalogue leads", [p for p in paths if re.search(
            r"watkins|snark|namedgraph|specialgraph|smallgraph|graphdata|tkz-berge|"
            r"\.(?:g6|s6|graph6)(?:\.gz)?$", p, re.I)][:100])
for d in ("/var/cache/apt/archives", "/usr/share/sagemath", "/usr/share/nauty"):
    p = Path(d)
    if p.is_dir():
        print("public cached catalogues", d, sorted(x.name for x in p.iterdir()
              if re.search("sage|nauty|graph|snark|berge", x.name, re.I))[:40])

# Independently verify the universal cut result with explicit finite sets,
# not a second SAT solver asserting that a signature remains uncovered.
# For four fixed pendant colors, maintain the actual set of maximal opposite
# signatures still needing a witness. Every SAT model deletes a checked
# Cartesian product of signatures. Also retain a reproducible sample coloring.
def norm(e):
    return tuple(sorted(e))

def canon(t,j):
    maps = [{},{}]
    ans = []
    for c in t:
        m = maps[c>=j]
        if c not in m:
            m[c] = (j if c>=j else 0)+len(m)
        ans.append(m[c])
    return tuple(ans)

E0 = [(0,15),(0,16),(0,17),(1,6),(1,14),(1,17),(7,10),(7,13),(7,14),
      (8,9),(8,12),(8,14),(9,11),(9,13),(10,11),(10,12),(5,6),(6,15)]
pieces = [
    ([(2,5),(2,13),(2,17),(3,4),(3,11),(3,16),(4,12),(4,15),(5,16),(9,13)],
     [16,17,4,6]),
    ([(2,6),(2,13),(2,16),(3,5),(3,12),(3,17),(4,5),(4,11),(4,16),(5,15)],
     [16,17,5,6])]
for extra,ports in pieces:
    B = nx.Graph(E0+extra)
    assert len(B)==18 and set(dict(B.degree()).values())=={3}
    B.remove_nodes_from([0,15])
    P = [norm((v,18+i)) for i,v in enumerate(ports)]
    B.add_edges_from(P)
    E = sorted(map(norm,B.edges()))
    L = nx.line_graph(B)
    dist = {norm(e):{norm(f):d for f,d in ds.items()}
            for e,ds in nx.all_pairs_shortest_path_length(L)}
    I = [[e for e in E if v in e and e!=P[i]] for i,v in enumerate(ports)]
    assert list(map(len,I))==[2]*4
    for j,h in ((2,4),(1,7)):
        k = j+h
        def var(e,c):
            return 1+k*E.index(e)+c
        C = []
        for e in E:
            row = [var(e,c) for c in range(k)]
            C += [row]+[[-a,-b] for a,b in combinations(row,2)]
        for e,f in combinations(E,2):
            C.extend([-var(e,c),-var(f,c)] for c in range(k)
                     if dist[e][f] <= 1+(c>=j))
        reps = Counter(canon(t,j) for t in product(range(k),repeat=4))
        raw_count = orbit_count = witness_count = 0
        sample = None
        with Solver(name="m22",bootstrap_with=C) as s:
            for t,mult in sorted(reps.items()):
                choices = [tuple(combinations([c for c in range(j,k) if c!=tc],2)) for tc in t]
                # Integers are exact bitsets: bit n denotes one ordered
                # signature in the mixed-radix product of the four choices.
                N = 1
                strides = []
                for cs in choices:
                    strides.append(N)
                    N *= len(cs)
                universe = (1<<N)-1
                # mask[i][r] selects signatures with the r-th pair at port i.
                masks = []
                for i,cs in enumerate(choices):
                    m = strides[i]
                    period = len(cs)*m
                    repeat = universe//((1<<period)-1)
                    masks.append([(((1<<m)-1)<<(r*m))*repeat for r in range(len(cs))])
                left = universe
                orbit_count += N
                raw_count += mult*N
                while left:
                    n = (left & -left).bit_length()-1
                    D = [cs[(n//strides[i])%len(cs)] for i,cs in enumerate(choices)]
                    assumptions = [var(e,c) for e,c in zip(P,t)]
                    assumptions += [-var(e,c) for i,es in enumerate(I) for e in es for c in D[i]]
                    assert s.solve(assumptions=assumptions), (ports,j,h,t,D)
                    model = set(s.get_model())
                    color = {e: next(c for c in range(k) if var(e,c) in model) for e in E}
                    assert tuple(color[e] for e in P)==t
                    assert all(dist[e][f] >= 2+(color[e]>=j) for e,f in combinations(E,2)
                               if color[e]==color[f])
                    covered = universe
                    for i,cs in enumerate(choices):
                        own = {color[e] for e in I[i]}
                        covered &= sum(mask for ds,mask in zip(cs,masks[i]) if own.isdisjoint(ds))
                    assert (covered>>n)&1
                    left &= ~covered
                    witness_count += 1
                    if sample is None:
                        sample = (t,D,''.join(str(color[e]) for e in E))
        expected = (j*(h*(h-1)//2)+h*((h-1)*(h-2)//2))**4
        assert raw_count==expected
        print("ports",ports,"palette",(j,h),"tuples",len(reps),
              "maximal signature cases with canonical tuples",orbit_count,
              "labeled cases",raw_count,"verified colorings",witness_count,
              "sample (tuple, opposite forbidden pairs, lex edge colors)",sample,flush=True)
```
