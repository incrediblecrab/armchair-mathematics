```python
from fractions import Fraction
from itertools import combinations
from functools import reduce
from operator import or_
from sympy import primerange, nextprime
import networkx as nx

# (c,d) denotes the row c+d*b. Anchor a largest support at a row 0.
# Every candidate row is in U=A-A. Every block meeting U starts at u-a;
# all row incidences are therefore comparisons of elements of W=U-A+A.
A = {(0,0), (1,0), (2,0), (0,1)}
def diff(X,Y):
    return {(c-e,d-f) for c,d in X for e,f in Y}
U = diff(A,A)
W = sorted(diff(U,U))
V = diff(W,W) - {(0,0)}
slopes = {Fraction(-c,d) for c,d in V if d}
M = max(max(abs(c*f-e*d) for c,d in V for e,f in V),
        max(max(abs(c),abs(d)) for c,d in V))
assert {Fraction(k) for k in (0,1,2)} <= slopes

# For q>M different rational slopes cannot coincide modulo q (their
# nonzero determinant has magnitude <=M); nonzero constants stay nonzero.
# A prime with more residues than slopes realizes the no-collision type too.
p = int(nextprime(max(M,len(slopes),43)))
def signature(q,b):
    labels = {}
    return tuple(labels.setdefault((c+d*b)%q,len(labels)) for c,d in W)

reps = {}
for q in [*map(int,primerange(7,M+1)),p]:
    for b in range(3,q):
        reps.setdefault(signature(q,b),(q,b))
large = {signature(p,b) for b in range(3,p)}
assert len(large) == len(slopes)-3+1
previous = {signature(int(q),b) for q in primerange(7,44) for b in range(3,int(q))}
print("formal row counts |U|,|W|; determinant/coefficient cutoff:",
      len(U),len(W),M)
print("rational slopes, representative large prime, large-prime types, all types:",
      len(slopes),p,len(large),len(reps))
print("types absent from previous 238-parameter run:",len(reps.keys()-previous))

def mask(xs):
    return sum(1 << x for x in xs)
def subs(w):
    u = w
    while u:
        yield u
        u = (u-1)&w
    yield 0

upper = [[0]*5 for _ in range(4)]
attainer = {}
for q,b in reps.values():
    for base,hs in [((1,2,b),(1,)), ((0,1,2,b),(2,3))]:
        blocks = [mask((a+i)%q for a in base) for i in range(q)]
        allowed = {u for w in blocks for u in subs(w)}
        for anchor in sorted(u for u in allowed if u&1):
            s = anchor.bit_count()
            containing = [w for w in blocks if not anchor&~w]
            if reduce(or_,containing).bit_count() <= 4:
                continue
            vertices = {u for w in containing for u in subs(w)
                        if 0 < u.bit_count() <= s}
            g = nx.Graph()
            g.add_nodes_from(sorted(vertices))
            g.add_edges_from((u,v) for u,v in combinations(vertices,2)
                             if (u|v) in allowed)
            for C in nx.find_cliques(g):
                assert anchor in C
                if reduce(or_,C).bit_count() <= 4:
                    continue
                for h in hs:
                    val = 1+sum(((1<<h)-1)**u.bit_count() for u in C)
                    if val > upper[h][s]:
                        upper[h][s] = val
                        attainer[h,s] = q,b
for h in (1,2,3):
    cap = 1 << (4*h-1)
    assert max(upper[h]) <= cap
    print("h, nonlocal relaxation by largest support s=1..4 (0=none), exact overall maximum:",
          h,upper[h][1:],cap)
    print("parameters attaining nonzero row bounds:",
          [attainer.get((h,s)) for s in (1,2,3,4)])

q,b,h = 7,4,1
D = {1,2,4}
B = set(range(q))-D
holes = [set()]+[{x} for x in range(q)]
print("h=1 nonlocal equality witness, B =",sorted(B),
      "; hole order: empty, {0}, ..., {6}")
for j,H in enumerate(holes):
    cert = []
    for K in holes[:j+1]:
        t = next(t for t in range(q) if (H|K) <= {(x+t)%q for x in D})
        assert t not in H|K and not ((H|K) & {(x+t)%q for x in B})
        cert.append(t)
    print(*cert)
```
