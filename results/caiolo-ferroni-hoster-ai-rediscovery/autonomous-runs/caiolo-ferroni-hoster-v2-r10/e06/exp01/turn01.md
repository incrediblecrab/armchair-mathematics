```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from math import comb
import networkx as nx
import sympy as sp
from sympy.polys.rings import ring

atlas = nx.graph_atlas_g()
N = [len(g) for g in atlas]
def edgebit(i, j):
    i, j = sorted((i, j))
    return 1 << (j*(j-1)//2+i)

# Only proper quotients need canonicalization; none have more than six vertices.
lookup = [{} for _ in range(7)]
for idx, graph in enumerate(atlas):
    n = len(graph)
    if n > 6:
        break
    edges = list(graph.edges())
    for perm in permutations(range(n)):
        code = sum(edgebit(perm[i], perm[j]) for i, j in edges)
        lookup[n][code] = idx
assert [len(x) for x in lookup] == [2**comb(k, 2) for k in range(7)]

R, u = ring("u", sp.ZZ)
t = sp.Symbol("t")
upow = [(1+u)**i for i in range(8)]
def shifted(row):
    return sum((c*upow[i] for i, c in enumerate(row) if c), R.zero)
def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d

def sturm_certificate(coeff):
    p = sp.Poly.from_list(coeff[::-1], gens=t, domain=sp.QQ)
    sf = p.sqf_part()
    seq = sf.sturm()
    def variations(vals):
        signs = [1 if z > 0 else -1 for z in vals if z]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    v = (variations([q.LC()*(-1)**q.degree() for q in seq]),
         variations([q.eval(0) for q in seq]),
         variations([q.LC() for q in seq]))
    return sf.degree(), v

# Isolate only on the admissible half-line u=m-1 >= 0.
def parameter_cuts(f):
    assert f
    if all(c > 0 for c in f.values()) or all(c < 0 for c in f.values()):
        return [] if f.get((0,), 0) else [(sp.S.Zero, sp.S.Zero)]
    U = sp.Symbol("U")
    p = sp.Poly.from_dict(dict(f), gens=U, domain=sp.ZZ)
    return [ab for ab, mult in p.intervals(inf=0, eps=sp.Rational(1,4))]

# (-1)^n m^n chi_G(-1/m), calculated independently via stable partitions.
def chromatic_constant(n, stable):
    @lru_cache(None)
    def sizes(s):
        if not s:
            return (1,)
        out = [0]*(s.bit_count()+1)
        for block in stable[s]:
            for k, count in enumerate(sizes(s^block)):
                out[k+1] += count
        return out
    m = 1+u
    out, falling = R.zero, R.one
    for k, count in enumerate(sizes((1<<n)-1)):
        out += count*(-m)**(n-k)*falling
        falling *= 1+k*m
    return out

H = {0:[[1]]}
stats = defaultdict(Counter)
probe_set = [(p,q) for p,q in [(8,1),(4,1),(2,1),(1,1),(3,4),(1,2),
                                (1,3),(1,4),(1,5),(1,6),(1,8),(1,12),
                                (1,16),(1,24),(1,32),(1,64),(1,128)]]
common = {(n,s):set(probe_set) for n in (5,6,7) for s in (-1,1)}
examples = {}
for idx, graph in enumerate(atlas[1:], 1):
    n = len(graph)
    full = (1<<n)-1
    adj = [sum(1<<j for j in graph[i]) for i in range(n)]
    nb = [0]*(full+1)
    for s in range(1,full+1):
        a = s & -s
        nb[s] = nb[s^a] | adj[a.bit_length()-1]
    connected = [False]*(full+1)
    for s in range(1, full+1):
        reached = s & -s
        while True:
            nxt = reached | (s & nb[reached])
            if nxt == reached:
                break
            reached = nxt
        connected[s] = reached == s
    allowed, stable = [[] for _ in nb], [[] for _ in nb]
    for s in range(1,full+1):
        pivot = s & -s
        rest = sub = s^pivot
        while True:
            b = pivot|sub
            if connected[b]:
                allowed[s].append(b)
            if not (b & nb[b]):
                stable[s].append(b)
            if not sub:
                break
            sub = (sub-1)&rest

    counts = Counter()
    blocks = []
    def visit(s, code, power):
        k = len(blocks)
        if not s:
            if k < n:
                counts[lookup[k][code], power] += 1
            return
        visit(s^(s&-s), code, power)  # pivot lies in the zero set
        for b in allowed[s]:
            links = sum(1<<j for j, prev in enumerate(blocks) if prev & nb[b])
            blocks.append(b)
            visit(s^b, code | (links << (k*(k-1)//2)), power+b.bit_count()-1)
            blocks.pop()
    visit(full, 0, 0)

    h = [[0]*(n+1) for _ in range(n+1)]
    h[n][0] = (-1)**n
    for (child, power), count in counts.items():
        d = n-N[child]
        factor = (-1)**(d+1)*count
        for i, row in enumerate(H[child]):
            for j, c in enumerate(row):
                if c:
                    v = c*factor
                    for a in range(d+1):
                        h[i+a][j+power] += v
    assert not any(h.pop()) and h == h[::-1]
    H[idx] = h
    if n < 5:
        continue
    D = n-1
    raw = []
    for j in range(D//2+1):
        row = h[j][:]
        for k in range(j):
            b = comb(D-2*k, j-k)
            row = [v-b*w for v,w in zip(row,raw[k])]
        raw.append(row)
    g = list(map(shifted,raw))
    assert g[0] == chromatic_constant(n, stable)
    delta = disc(g)
    boundaries = parameter_cuts(delta) + parameter_cuts(g[-1])
    reps = {0}
    for lo,hi in boundaries:
        reps.update(range(max(0,int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
    stats[n]["graphs"] += 1
    stats[n]["parameter_boundaries_with_multiplicity_ignored_per_polynomial"] += len(boundaries)
    stats[n]["max_disc_degree"] = max(stats[n]["max_disc_degree"],delta.degree())
    for a in sorted(reps):
        coeff = [sum(c*a**i for (i,),c in f.items()) for f in g]
        sd,v = sturm_certificate(coeff)
        stats[n][("Sturm",sd,v)] += 1
        if coeff[0] <= 0 or v[0]-v[1] != sd:
            hx = [sum(c*(a+1)**i for i,c in enumerate(row)) for row in h]
            print("CANDIDATE",idx, n, sorted(graph.edges()), "m",a+1,
                  "H ascending", hx, "gamma", coeff, "square-free gamma Sturm",sd,v,flush=True)
    for sign in (-1,1):
        for p,q in list(common[n,sign]):
            z = sign*sum(((-p)**j*q**(len(g)-1-j)*f for j,f in enumerate(g)),R.zero)
            if z.get((0,),0) <= 0 or any(c<0 for c in z.values()):
                common[n,sign].remove((p,q))
    if n == 7 and all(len(graph[i])==2 for i in graph) and nx.is_connected(graph):
        examples["C7: rows [m^0,...], gamma ascending"] = raw
    if idx+1 == len(atlas) or N[idx+1] > n:
        print("n",n,dict(stats[n]),"common signed probes",
              {s:[f"-{p}/{q}" for p,q in probe_set if (p,q) in common[n,s]]
               for s in (-1,1)},flush=True)
print(examples)
```
