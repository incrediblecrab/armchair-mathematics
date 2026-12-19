```python
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from shutil import which
import subprocess
import networkx as nx
from sympy import divisors, factorint, primerange, totient

# Look for the offline table library; do not download anything.
gap = which("gap")
print("GAP executable:", gap)
for root in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg")):
    if root.is_dir():
        print("CTblLib packages at", root,
              [p.name for p in root.iterdir() if p.name.lower().startswith("ctbllib")])
if gap:
    query = """
if LoadPackage("ctbllib") <> fail then
  Print("CTblLib ", PackageInfo("ctbllib")[1].Version, "\\n");
  t := CharacterTable("2F4(2)'");;
  Print("Tits group maximal table identifiers: ", Maxes(t), "\\n");
  Print("Simple table count: ", Length(AllCharacterTableNames(IsSimple,true)), "\\n");
fi;
QUIT;
"""
    result = subprocess.run([gap, "-q", "-b"], input=query, text=True,
                            capture_output=True, timeout=90)
    print(result.stdout, result.stderr)

# First scan: Dickson's nonsoluble maximal subgroup types in PSL2(q),
# q <= 1024. Reconstruct the class tables instead of assuming stored fusions.
def linear_table(q, p, pgl=False):
    d = 1 if pgl or p == 2 else 2
    size = q * (q*q - 1) // d
    rows = [(1, size)]
    rows += [(p, q)] * (1 if pgl or p == 2 else 2)
    for t in ((q-1)//d, (q+1)//d):
        for m in map(int, divisors(t)):
            if m == 2:
                rows.append((2, 2*t))
            elif m > 2:
                rows.extend([(m, t)] * (int(totient(m))//2))
    assert all(size % c == 0 for _, c in rows)
    assert sum(size//c for _, c in rows) == size
    return size, rows

def by_order(rows):
    out = defaultdict(list)
    for m, c in rows:
        out[m].append(c)
    return out

def evaluate(q, p, size, grows, hrows):
    G, H = by_order(grows), by_order(hrows)
    lower_count = exact_count = 0
    missing = []
    for m, gc in G.items():
        # In PSL2, ambient classes of any one order have equal weight.
        assert len(set(gc)) == 1
        hc = H.get(m, [])
        graph = nx.Graph()
        left = [("h", i) for i in range(len(hc))]
        right = [("g", j) for j in range(len(gc))]
        graph.add_nodes_from(left + right)
        graph.add_edges_from((a, b) for a, ch in zip(left, hc)
                             for b, cg in zip(right, gc) if cg % ch == 0)
        match = nx.bipartite.maximum_matching(graph, top_nodes=left)
        lower_count += (len(gc) - sum(a in match for a in left)) * (size//gc[0])

        # Independent actual image, not inferred from the matching:
        # for semisimple m, powers of one order-m element meet every
        # ambient order-m class (the eigenvalue parameters are modulo inversion).
        # For odd p, unipotent classes are the two square types. An odd-degree
        # subfield preserves both; PGL2 of a quadratic subfield has just one
        # unipotent class. The exceptional A5 in q=9 also has just one.
        hit = min(len(hc), len(gc)) if m == p else (len(gc) if hc else 0)
        if hit < len(gc):
            missing.append((m, len(gc)-hit, gc[0]))
            exact_count += (len(gc)-hit) * (size//gc[0])
    assert lower_count <= exact_count
    return Fraction(lower_count, size), Fraction(exact_count, size), sorted(missing)

a5 = [(1,60), (2,4), (3,3), (5,5), (5,5)]
results = []
for p in map(int, primerange(2, 1025)):
    f, q = 1, p
    while q <= 1024:
        candidates = []
        if (f == 1 and p > 5 and p % 10 in (1,9)) or (f == 2 and p % 10 in (3,7)):
            candidates.append(("exceptional A5", a5))
        for r in factorint(f):
            q0 = p**(f//r)
            if q0 >= 4:
                pgl = (r == 2 and p != 2)
                _, hrows = linear_table(q0, p, pgl)
                candidates.append((f"{'PGL' if pgl else 'PSL'}2({q0})", hrows))
        if candidates:
            size, grows = linear_table(q, p)
            for label, hrows in candidates:
                lo, exact, missing = evaluate(q, p, size, grows, hrows)
                results.append((exact, lo, q, label, size, missing))
        f, q = f+1, q*p

target = Fraction(89,325)
print("PSL2 scan: ambient groups, subgroup types (not counting automorphic copies):",
      len({r[2] for r in results}), len(results))
print("Matching exclusions:", sum(r[1] >= target for r in results),
      "matching survivors:", sum(r[1] < target for r in results),
      "strict violations by actual image:", sum(r[0] < target for r in results))
for exact, lo, q, label, size, missing in sorted(results)[:5]:
    print(f"PSL2({q}) / {label}: matching >= {lo}, exact {exact}, "
          f"D={exact*size}/{size}; missing (order, multiplicity, centralizer)={missing}")
```
