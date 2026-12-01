```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
import networkx as nx
import sympy as sp

q = sp.symbols("q")
def P(x):
    return sp.Poly(x, q, domain=sp.ZZ)
zero, one, Q = P(0), P(1), P(q)

@cache
def gauss(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gauss(n-1, k-1) + Q**k * gauss(n-1, k)

# Column j is the contribution multiplying [z^(6-j)] chi_G(z)/z.
def flag_column(j):
    f = [one if j == 0 else zero]
    for mask in range(1, 32):
        ranks = [k for k in range(1, 6) if mask & (1 << (k-1))]
        v = gauss(6-j, ranks[0])
        for i, k in zip(ranks, ranks[1:]):
            v *= gauss(6-i, k-i)
        f.append(v)
    beta = f.copy()
    for bit in (1, 2, 4, 8, 16):
        for m in range(32):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [zero, zero, zero]
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[31 ^ s]
    return g

cols = [flag_column(j) for j in range(7)]
def gamma(w):
    return tuple(sum((col[k]*u for col,u in zip(cols,w) if u), zero)
                 for k in range(3))

def coeffs(p):
    return tuple(map(int, p.all_coeffs()))
def values(abc, n):
    return tuple(int(p.eval(n)) for p in abc)

assert values(gamma(coeffs(Q**2*(Q-1)**4)), 7) == (
    2262235492800, 2087818561817, 340285854134)

edges = list(combinations(range(7), 2))
ebit = {e: 1 << i for i,e in enumerate(edges)}
partitions = []
def enumerate_partitions(v, blocks, forbidden):
    if v == 7:
        partitions.append((len(blocks), forbidden))
        return
    for block in blocks:
        extra = sum(ebit[u,v] for u in block)
        block.append(v)
        enumerate_partitions(v+1, blocks, forbidden | extra)
        block.pop()
    enumerate_partitions(v+1, blocks+[[v]], forbidden)
enumerate_partitions(0, [], 0)
assert len(partitions) == 877

fall = [zero, one]
for k in range(2, 8):
    fall.append(fall[-1]*(Q-(k-1)))
def chromkey(G):
    em = sum(ebit[tuple(sorted(e))] for e in G.edges)
    n = Counter(k for k,f in partitions if not (f & em))
    return coeffs(sum((fall[k]*v for k,v in n.items()), zero))

# Two distinct cycles sharing an edge occur exactly in non-cactus graphs.
classes = defaultdict(list)
total = 0
for i, G in enumerate(nx.graph_atlas_g()):
    if len(G) != 7:
        continue
    total += 1
    if not any(G.subgraph(B).number_of_edges() > len(B)
               for B in nx.biconnected_components(G)):
        continue
    w = chromkey(G)
    assert w[0] == 1 and -w[1] == G.number_of_edges()
    classes[w].append(i)
print("7-vertex graphs, edge-overlap graphs, chromatic classes:",
      total, sum(map(len, classes.values())), len(classes))

seeds = {
    coeffs(Q**3*(Q-1)*(Q-2)**2): "diamond",
    coeffs(Q**3*(Q-1)*(Q-2)*(Q-3)): "K4",
    coeffs(fall[7]): "K7",
}
assert seeds.keys() <= classes.keys()
good = Counter()
least = {}
degrees = defaultdict(set)
failed = defaultdict(list)
first_ratios = []
for w, ids in classes.items():
    h = -w[1]
    a,b,c = gamma(w)
    ac, bb = a*c, b*b
    disc = bb-4*ac
    gap = 3*bb-16*ac                    # Positive iff 4ac/b^2 < 3/4.
    deriv = ac.diff()*b - 2*ac*b.diff() # Sign of ratio derivative for b>0.
    for name,p in (("a",a),("b",b),("c",c),("disc",disc),
                   ("gap",gap),("ratio_derivative",deriv)):
        cs = coeffs(p.shift(h))
        degrees[name].add(p.degree())
        if min(cs) >= 0 and max(cs) > 0:
            good[name] += 1
            least[name] = min(least.get(name, min(cs)), min(cs))
        else:
            failed[name].append((ids[0],h))
            if name == "disc":
                print("discriminant exception:", w, "sign at h:", p.eval(h),
                      "isolators on q>=h:", p.intervals(inf=h, eps=sp.Rational(1,1000)))
    n = next(n for n in range(h+1, 2*h+2) if len(sp.factorint(n)) == 1)
    A,B,C = values((a,b,c), n)
    R = Fraction(4*A*C, B*B)
    first_ratios.append((R, ids[0], n, w))
    if w in seeds:
        print(seeds[w], "h, first q, gamma, disc, ratio:", h, n, (A,B,C),
              B*B-4*A*C, R, "disc isolators (all real):", disc.intervals())
print("shift q=h+s: certified class counts, least coefficients, degrees:",
      dict(good), least, {k:sorted(v) for k,v in degrees.items()})
print("uncertified counts and first 5 graph atlas IDs with h:",
      {k:(len(v),v[:5]) for k,v in failed.items()})
print("at first admissible field per class: min, max (ratio, atlas ID, q, w):",
      min(first_ratios), max(first_ratios))
print("leading (degree, coefficient) for a,b,c,disc:",
      [(p.degree(),p.LC()) for p in (a,b,c,disc)])
```
