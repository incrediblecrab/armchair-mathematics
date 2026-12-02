```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm, prod
import os, pickle, tempfile

n, r = 15, 12

def flag_counts(sizes, long_lines=()):
    f = Counter()
    def line(S, sign):
        b = sum(sizes[i] for i in S)
        for i in S:
            f[sizes[i], b] += sign
    for p in combinations(range(len(sizes)), 2):
        line(p, 1)
    for S in long_lines:
        for p in combinations(S, 2):
            line(p, -1)
        line(S, 1)
    return +f

def nested_gamma(a, b):
    # Primal: first a elements parallel, first b on a line,
    # all other classes singleton, all other lines two-point.
    cap = (a, b-a, n-b)
    def dr(u):
        i,j,k = (c-v for c,v in zip(cap,u))
        return sum(u) + min(3, 2+k, 1+j+k, i+j+k) - 3
    types = list(product(*(range(c+1) for c in cap)))
    ranks = {u:dr(u) for u in types}
    flats = []
    for u in types:
        if all(ranks[u[:j]+(u[j]+1,)+u[j+1:]] > ranks[u]
               for j in range(3) if u[j] < cap[j]):
            flats.append(u)
    flats.sort(key=ranks.get, reverse=True)
    H = {}
    for u in flats:
        d = r-ranks[u]
        h = [0]*(d+1)
        h[d] = (-1)**d
        for v,hv in H.items():
            if not all(i<=j for i,j in zip(u,v)):
                continue
            g = ranks[v]-ranks[u]
            m = -(-1)**g * prod(comb(c-i,j-i) for c,i,j in zip(cap,u,v))
            for j,t in enumerate(hv):
                if t:
                    for k in range(g+1):
                        h[j+k] += m*t
        H[u] = h
    assert ranks[flats[-1]] == 0 and sum(ranks[u]==0 for u in flats)==1
    h = H[flats[-1]]
    assert h[-1]==0 and h[:-1]==h[:-1][::-1]
    G = []
    for j in range(6):
        G.append(h[j]-sum(G[i]*comb(11-2*i,j-i) for i in range(j)))
    return G

C = {}
for a in range(1,14):
    for b in range(a+1,15):
        sizes = [a]+[1]*(15-a)
        f = flag_counts(sizes, [tuple(range(b-a+1))])
        diag = f.pop((a,b))
        assert diag>0 and all(key in C for key in f)
        G = nested_gamma(a,b)
        C[a,b] = tuple(Fraction(G[j]-sum(m*C[key][j] for key,m in f.items()),diag)
                       for j in range(6))
D = lcm(*(c.denominator for v in C.values() for c in v))
W = {key:tuple(int(c*D) for c in v) for key,v in C.items()}

def gamma(sizes, lines):
    f = flag_counts(sizes,lines)
    g = [sum(m*W[key][j] for key,m in f.items()) for j in range(6)]
    assert not any(x%D for x in g)
    return tuple(x//D for x in g)

def evals(g):
    return (g[0],) + tuple((-1)**s*sum((-1)**j*q**(5-j)*x for j,x in enumerate(g))
                            for s,q in enumerate((400,30,6,1),1)) + (g[5],)

g = gamma([9,1,1,1,1,1,1],[(0,1,2,3),(0,4,5,6)])
half = tuple(sum(g[i]*comb(11-2*i,j-i) for i in range(j+1)) for j in range(6))
assert half == (44,130555,13011643,251045560,1540536354,3671361606)
work = tempfile.mkdtemp(prefix="corank3_n15_")
with open(os.path.join(work,"weights.pkl"),"wb") as file:
    pickle.dump((D,W),file)
print("Work directory:",work)
print("Basis size, common denominator:",len(W),D)
print("Pencil cross-check gamma:",g)
for s in [(8,4,2,1),(5,4,3,2,1),(3,3,3,2,2,1,1),(1,)*15]:
    g = gamma(s,[])
    print("Partition",s,"baseline gamma",g,"signed evaluations",evals(g))
```
