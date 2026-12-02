```python
from collections import Counter
from functools import cache
from itertools import groupby
from math import comb, gcd, prod
import networkx as nx
import sympy as sp

def times_linear(p, root):
    return tuple((p[i-1] if i else 0) - root*(p[i] if i < len(p) else 0)
                 for i in range(len(p)+1))

fall = [(1,)]
for j in range(12):
    fall.append(times_linear(fall[-1], j))

def from_partitions(counts):
    return tuple(sum(counts[k]*fall[k][i] for k in range(i, len(counts)))
                 for i in range(len(counts)))

def chrom(G):
    G = nx.convert_node_labels_to_integers(G)
    n = len(G)
    adj = [sum(1 << j for j in G[i]) for i in range(n)]
    counts = [0]*(n+1)
    blocks = []
    def visit(i):
        if i == n:
            counts[len(blocks)] += 1
            return
        for j, b in enumerate(blocks):
            if not (b & adj[i]):
                blocks[j] = b | (1 << i)
                visit(i+1)
                blocks[j] = b
        blocks.append(1 << i)
        visit(i+1)
        blocks.pop()
    visit(0)
    return from_partitions(counts)

catalog = {}
def add(p, family, description):
    if p not in catalog:
        catalog[p] = (Counter(), description)
    catalog[p][0][family] += 1

for G in nx.graph_atlas_g():
    if len(G) == 7 and nx.is_connected(G):
        add(chrom(G), "atlas", ("edges", tuple(sorted(G.edges()))))
assert sum(c["atlas"] for c, _ in catalog.values()) == 853

def parts(n, least=1):
    if not n:
        yield ()
    for j in range(least, n+1):
        for rest in parts(n-j, j):
            yield (j,) + rest

st = [[1]]
for i in range(1, 13):
    prev = st[-1]
    st.append([0] + [prev[k-1] + (k*prev[k] if k < i else 0)
                      for k in range(1, i+1)])

for n in range(7, 13):
    # Every chromatic polynomial of a connected clique sum of cliques:
    # start with K_w, then attach single vertices to j-cliques.
    for mask in range(1 << (n-2)):
        ends = [0] + [i for i in range(1, n-1) if mask & (1 << (i-1))] + [n-1]
        mult = tuple(b-a for a, b in zip(ends, ends[1:]))
        p = (0, 1)
        for j, v in enumerate(mult, 1):
            for _ in range(v):
                p = times_linear(p, j)
        add(p, "clique-sum profiles", ("multiplicities of roots 1,...,w-1", mult))
    for sizes in parts(n):
        if len(sizes) == 1:
            continue
        a = [1]
        for s in sizes:
            b = [0]*(len(a)+s)
            for i, v in enumerate(a):
                for j, w in enumerate(st[s]):
                    b[i+j] += v*w
            a = b
        add(from_partitions(a), "complete multipartite", ("parts", sizes))

def horner(desc, x):
    s = 0
    for v in desc:
        s = s*x + v
    return s

@cache
def gaussian(n, q):
    b = [[1]]
    for j in range(1, n+1):
        a = b[-1]
        b.append([1] + [a[t-1]+q**t*a[t] for t in range(1, j)] + [1])
    return b

def arrangement(p, h):
    n = len(p)-1
    return [sum(p[i]*h**(n-i)*comb(i,j)*(-1)**(i-j) for i in range(j,n+1))
            for j in range(n+1)]

@cache
def flag_weights(r):
    d = (r-1)//2
    full = (1 << (r-1))-1
    w = [[0]*(d+1) for _ in range(full+1)]
    for s in range(1 << (r-2)):
        if s & (s << 1):
            continue
        a = full ^ s
        t = a
        while True:
            w[t][s.bit_count()] += (-1)**((a ^ t).bit_count())
            if not t:
                break
            t = (t-1) & a
    return w

@cache
def flag_map(n, q, r):
    # Column t multiplies the number of surviving flats of least flag rank t.
    B = gaussian(n, q)
    W = flag_weights(r)
    A = [[0]*r for _ in W[0]]
    tail = [1]*len(W)
    for mask, w in enumerate(W):
        bit = mask & -mask
        t = bit.bit_length()
        rest = mask ^ bit
        if rest:
            u = (rest & -rest).bit_length()
            tail[mask] = B[n-t][u-t]*tail[rest]
        for k, v in enumerate(w):
            A[k][t] += v*tail[mask]
    return A

def primitive(a):
    g = gcd(*a)
    return [v//g for v in a] if g > 1 else a

def sturm(Q):
    # Descending coefficients. Every rescaling during division is positive.
    A = primitive(list(Q))
    B = primitive([a*i for a, i in zip(A, range(len(A)-1, 0, -1))])
    chain = [A, B]
    while len(B) > 1:
        R = A
        c, s = abs(B[0]), 1 if B[0] > 0 else -1
        while len(R) >= len(B):
            e = R[0]*s
            R = [c*R[i]-(e*B[i] if i < len(B) else 0) for i in range(1,len(R))]
            while R and not R[0]:
                R.pop(0)
            if R:
                R = primitive(R)
        if not R:
            break
        A, B = B, [-v for v in R]
        chain.append(B)
    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (variations([a[0]*(-1)**(len(a)-1) for a in chain]),
            variations([a[-1] for a in chain]),
            variations([a[0] for a in chain]), len(chain[-1])-1)

def independent(p, h, q, r, N, Q):
    # Count ordered row tuples by their span, without arrangement coefficients.
    n = len(p)-1
    M = [1]
    for t in range(1, r):
        z = q**t
        total = h**n * horner(reversed(p), (z-1)//h)
        span = [1]
        for i in range(t):
            span.append(span[-1]*(z-q**i))
        v, rem = divmod(total-sum(a*b for a,b in zip(M,span)), span[t])
        assert rem == 0
        M.append(v)
    assert M == N[:r]
    # Solve C H* = Z(-x) downward from the unique truncation top.
    # Agreement at r+1 integers checks the entire degree-at-most-r identity.
    B = gaussian(n,q)
    for x in range(r+1):
        H = [0]*r + [1]
        for i in reversed(range(r)):
            H[i] = (-x)**(r-i)
            for j in range(i+1,r+1):
                count = 1 if j == r else M[j] if i == 0 else B[n-i][j-i]
                gap = j-i
                H[i] -= count*(-1)**gap*sum(x**k for k in range(gap+1))*H[j]
        assert H[0] == sum(a*x**k*(1+x)**(r-1-2*k) for k,a in enumerate(Q))

powers = set()
for prime in sp.primerange(2, 4097):
    v = int(prime)
    while v <= 4096:
        powers.add(v)
        v *= int(prime)
powers = sorted(powers)
hs = (1,2,3,4,6,8)
@cache
def fields(m, h, count):
    ans = [q for q in powers if q > m and (q-1) % h == 0][:count]
    assert len(ans) == count
    return ans

cycle = chrom(nx.cycle_graph(7))
tail_graph = nx.Graph([(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,6)])
triangle_tail = chrom(tail_graph)
stats, coverage = Counter(), Counter()
common = {r: dict.fromkeys(range(1,49)) for r in (7,9,11)}
seen_example = set()

for n in range(7,13):
    for p, (families, description) in catalog.items():
        if len(p) != n+1:
            continue
        edges = -p[-2]
        for h in hs:
            m = n+h*edges
            c = arrangement(p,h)
            assert c[-1] == 1 and c[-2] == -m and sum(c) == 0
            for q in fields(m,h,2 if n == 7 else 1):
                B = gaussian(n,q)
                N = [1] + [sum(c[j]*B[j][t] for j in range(t,n+1))
                           for t in range(1,n+1)]
                assert N[1]*(q-1) == horner(reversed(c),q) and N[n] == 1
                for r in (7,9,11):
                    if r > n:
                        continue
                    Q = tuple(sum(a*b for a,b in zip(row,N)) for row in flag_map(n,q,r))
                    d = (r-1)//2
                    assert Q[0] > 0
                    sig = sturm(Q)
                    stats[r,sig] += 1
                    for family, weight in families.items():
                        coverage[r,family] += weight
                    if Q[-1] <= 0 or sig != (d,0,0,0):
                        independent(p,h,q,r,N,Q)
                        y = sp.Symbol("y")
                        f = sp.Poly.from_list(list(Q), gens=y).sqf_part()
                        while f.eval(0) == 0:
                            f = f.exquo(sp.Poly(y,y))
                        bad = f.count_roots(-sp.oo,0) != f.degree()
                        print("EXCEPTION", "COUNTEREXAMPLE" if bad else "non-simple or zero",
                              n,description,"chromatic asc",p,"h,q,r",h,q,r,
                              "Q descending",Q,"Sturm",sig,flush=True)
                        if bad:
                            raise SystemExit
                    # Exact common-cut scan at y=-a/(8q).
                    scaled = [v*(8*q)**k for k,v in enumerate(Q)]
                    for a, old in list(common[r].items()):
                        v = horner(scaled,-a)
                        sign = (v > 0)-(v < 0)
                        if sign and old in (None,sign):
                            common[r][a] = sign
                        else:
                            del common[r][a]
                    paired = n == 7 and h == 2 and q == 23 and p in (cycle,triangle_tail)
                    if paired or r not in seen_example:
                        independent(p,h,q,r,N,Q)
                        seen_example.add(r)
                        if paired:
                            print("MATCHED", "C7" if p == cycle else "triangle+4-edge tail",
                                  "h,q,r",h,q,r,"N1",N[1],"Q descending",Q,"Sturm",sig,flush=True)
    print("finished n",n,"distinct chromatic polynomials",
          sum(len(p)==n+1 for p in catalog),"cumulative Sturm counts",dict(stats),flush=True)

print("coverage (overlaps between families not removed here)",dict(coverage))
for r, data in common.items():
    runs = []
    for sign, g in groupby(range(48,0,-1), key=data.get):
        a = list(g)
        if sign:
            runs.append((a[-1],a[0],sign))
    print("rank",r,"unanimous sign runs (a_min,a_max,sign) at y=-a/(8q)",runs)
```
