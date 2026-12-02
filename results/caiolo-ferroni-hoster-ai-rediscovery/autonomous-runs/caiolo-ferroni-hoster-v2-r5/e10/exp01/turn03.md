```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb
import networkx as nx
import sympy as sp

m, t = sp.symbols("m t")
atlas = nx.graph_atlas_g()

def edgebit(i, j):
    i, j = sorted((i, j))
    return 1 << (j*(j-1)//2 + i)

# Every proper upper interval of an atlas example has at most six live blocks.
lookup = [{} for _ in range(7)]
for idx, D in enumerate(atlas):
    n = len(D)
    if n > 6:
        break
    edges = list(D.edges())
    for perm in permutations(range(n)):
        lookup[n][sum(edgebit(perm[i], perm[j]) for i,j in edges)] = idx
assert [len(x) for x in lookup] == [2**(k*(k-1)//2) for k in range(7)]

@cache
def parts(s):
    if not s:
        return ((),)
    v = s & -s
    rest = s ^ v
    out = []
    b = rest
    while True:
        out.extend((b|v,)+p for p in parts(rest ^ b))
        if not b:
            return tuple(out)
        b = (b-1) & rest

def coarsenings(D):
    n = len(D)
    a = [sum(1<<j for j in D[i]) for i in range(n)]
    nb = [0]*(1<<n)
    conn = [False]*(1<<n)
    for s in range(1,1<<n):
        v = s & -s
        nb[s] = nb[s^v] | a[v.bit_length()-1]
        q = v
        while True:
            new = q | (nb[q] & s)
            if new == q:
                break
            q = new
        conn[s] = q == s
    mult = Counter()
    for s in range(1<<n):
        for p in parts(s):
            k = len(p)
            if k == n or not all(conn[b] for b in p):
                continue
            code = sum(1 << (j*(j-1)//2+i) for j in range(k)
                       for i in range(j) if nb[p[i]] & p[j])
            mult[lookup[k][code], s.bit_count()-k] += 1
    return mult

def stretch(p,d):
    return tuple(sum(p[max(0,i-d):i+1]) for i in range(len(p)+d))

H = {0: ((1,),)}  # Rows indexed by degree in m; within rows, degree in x.
Fgraphic = {}
@cache
def child_rows(q,d):
    return tuple(stretch(row,d) for row in H[q])

def gamma(h):
    r = len(h)-1
    g = []
    for i in range(r//2+1):
        g.append(h[i]-sum(c*comb(r-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def add(*terms):
    z = [0]*max(len(p) for c,p in terms)
    for c,p in terms:
        for i,v in enumerate(p):
            z[i] += c*v
    return z

def mul(*polys):
    z = [1]
    for p in polys:
        w = [0]*(len(z)+len(p)-1)
        for i,a in enumerate(z):
            for j,b in enumerate(p):
                w[i+j] += a*b
        z = w
    return z

def disc(g):
    if len(g) < 3:
        return [1]
    d,c,b = g[:3]
    if len(g) == 3:
        return add((1,mul(c,c)),(-4,mul(b,d)))
    a = g[3]
    return add((1,mul(b,b,c,c)),(-4,mul(a,c,c,c)),(-4,mul(b,b,b,d)),
               (-27,mul(a,a,d,d)),(18,mul(a,b,c,d)))

def positive(p):
    if all(c >= 0 for c in p) and any(p):
        return "raw"
    shifted = [sum(c*comb(i,j) for i,c in enumerate(p) if i>=j) for j in range(len(p))]
    if shifted[0] > 0 and min(shifted) >= 0:
        return "shift"
    f = sp.Poly.from_list(list(reversed(p)),m,domain=sp.QQ)
    if f.eval(1)>0 and f.count_roots(1,sp.oo)==0:
        return "Sturm"
    return "unresolved"

def var(s):
    s = [a for a in s if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

@cache
def base_sturm(g):
    f = sp.Poly.from_list(g[::-1],t,domain=sp.QQ)
    sf = f.sqf_part()
    chain = sf.sturm()
    return (sf.degree(), var([sp.sign(q.LC())*(-1)**q.degree() for q in chain]),
            var([sp.sign(q.eval(0)) for q in chain]))

sample = nx.Graph()
sample.add_edges_from([(0,1),(0,2),(2,3),(3,1),(0,4),(4,5),(5,6),(6,1)])
stats = defaultdict(Counter)
unresolved = []
for idx,D in enumerate(atlas[1:],1):
    n = len(D)
    connected = nx.is_connected(D)
    if n == 7 and not connected:
        continue
    mult = coarsenings(D)
    h = [[0]*(n+1) for _ in range(n)]
    h[0][n] = (-1)**n
    f = [0]*n
    for (q,u),count in mult.items():
        d = n-len(atlas[q])
        w = (-1)**(d+1)*count
        for e,row in enumerate(child_rows(q,d)):
            for j,v in enumerate(row):
                h[u+e][j] += w*v
        if connected and u==d:
            for j,v in enumerate(stretch(Fgraphic[q],d)):
                f[j] += w*v
    assert all(row[-1]==0 and row[:-1]==row[-2::-1] for row in h)
    H[idx] = tuple(tuple(row[:-1]) for row in h)
    if not connected:
        continue
    Fgraphic[idx] = tuple(f) if n>1 else (1,)
    assert H[idx][-1] == Fgraphic[idx]
    gm = tuple(zip(*(gamma(row) for row in H[idx])))
    delta = disc(gm)
    methods = tuple(positive(p) for p in (gm[0],gm[-1],delta))
    cert = base_sturm(tuple(map(sum,gm)))
    d = (n-1)//2
    stats[n][methods,cert] += 1
    if "unresolved" in methods or cert!=(d,d,0):
        unresolved.append((idx,gm,methods,cert))
    if n==7 and len(D.edges())==8 and nx.is_isomorphic(D,sample):
        print("theta (1,3,4): gamma coefficients, each ascending powers of m:",gm)
        print("delta degree, smallest coefficient, methods, base Sturm:",
              len(delta)-1,min(delta),methods,cert)
print("n, cases, histograms ((constant, leading, discriminant positivity methods), base Sturm)")
for n,counts in sorted(stats.items()):
    print(n,sum(counts.values()),dict(counts))
print("unresolved",len(unresolved),unresolved[:5])
```
