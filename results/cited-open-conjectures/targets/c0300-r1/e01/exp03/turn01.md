```python
from fractions import Fraction
import networkx as nx

# Two adjacent hubs. Each rail has three a-b paths: aub, avb, acdb.
V = ["x", "y"] + [f"{v}{r}" for r in (1, 2) for v in "uvabcd"]
E = [("x", "y")]
for r in (1, 2):
    E += [(f"{p}{r}", f"{q}{r}") for p, q in
          ("au", "ub", "av", "vb", "ac", "cd", "db")]
    E += [("x", f"u{r}"), ("y", f"v{r}")]
bit = {v: 1 << j for j, v in enumerate(V)}
edges = [bit[p] | bit[q] for p, q in E]
hubs = bit["x"] | bit["y"]
ind = [s for s in range(1 << len(V)) if all(s & e != e for e in edges)]

def scores(s):
    return s.bit_count(), s.bit_count() + (s & hubs).bit_count()

def maxima(sets):
    return tuple(map(max, zip(*(scores(s) for s in sets))))

print("Rail edges: au ub av vb ac cd db; hub edges: xy, x-u_r, y-v_r")
print("Local maxima (cardinality, weight), by selected hub:")
for h in (0, bit["x"], bit["y"]):
    print({0: "neither", bit["x"]: "x", bit["y"]: "y"}[h],
          maxima(s for s in ind if s & hubs == h))

# Each row uses the indicated letters on BOTH rails.
rows = [("x", "vc"), ("x", "ab"), ("x", "ad"),
        ("y", "ud"), ("y", "ab"), ("y", "bc"),
        ("", "uvc"), ("", "uvd")]
outcomes = [sum(bit[v] for v in h) +
            sum(bit[f"{v}{r}"] for r in (1, 2) for v in letters)
            for h, letters in rows]
assert all(s in ind for s in outcomes)
counts = {v: sum(bool(s & bit[v]) for s in outcomes) for v in V}
print("Eight equally likely rows:", rows)
print("Occurrences out of eight:", counts)
assert set(counts.values()) == {3}
assert all(not (s & bit["d1"] and s & bit["c1"]) for s in outcomes)

# Exact path DP: the only forbidden transition is previous d1 and current c1.
def boundary(s):
    return bool(s & bit["c1"]), bool(s & bit["d1"])

local = {b: maxima(s for s in ind if boundary(s) == b)
         for b in sorted({boundary(s) for s in ind})}
print("Local maxima by (c1 selected, d1 selected):", local)
dp = {False: (0, 0)}
G = nx.Graph()
for k in range(1, 17):
    i = k - 1
    G.add_edges_from(((i, p), (i, q)) for p, q in E)
    if i:
        G.add_edge((i - 1, "d1"), (i, "c1"))
    dp = {d: tuple(max(prev[j] + val[j]
                       for last, prev in dp.items()
                       for (c, out), val in local.items()
                       if out == d and not (last and c))
                   for j in (0, 1)) for d in (False, True)}
    if k not in (1, 2, 3, 8, 16):
        continue
    n, W = len(G), sum(1 + (v in ("x", "y")) for _, v in G)
    alpha, A = map(max, zip(*dp.values()))
    assert nx.is_connected(G) and nx.check_planarity(G)[0]
    assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
    for s in outcomes:
        assert all(not (s & bit[p] and s & bit[q]) for (_, p), (_, q) in G.edges())
    print(f"k={k}: n={n}, W={W}, alpha={alpha}, A={A}, "
          f"alpha/n={Fraction(alpha,n)}, A/W={Fraction(A,W)}, "
          f"8A-3W={8*A-3*W}, chi_f in [{Fraction(W,A)}, {Fraction(8,min(counts.values()))}]")
```
