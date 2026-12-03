```python
from itertools import combinations
from collections import Counter
import sympy as sp

E = 255
pts = [1 << i for i in range(8)]
pairs = [pts[i] | pts[i+4] for i in range(4)]
A, B = pairs[0], pairs[2]
def sub(x, y): return x & ~y == 0
L = [x | y for x, y in combinations(pts, 2)]
Q = {x | y for x, y in combinations(pairs, 2)} - {A | B}
H = sorted(Q | {x | y | z for x, y, z in combinations(pts, 3)
                if not any(sub(x | y | z, q) for q in Q)})
F = [0] + pts + L + H + [E]
inc = {l: [h for h in H if sub(l, h)] for l in L}
def join(x, y):
    return min((s for s in F if sub(x | y, s)), key=int.bit_count)

u, v = sp.symbols("u v")
d = {s: sp.Symbol("d%d" % s) if s in L+H and s not in (A, B)
     else sp.Integer(2 if s == E else 0) for s in F}
h = {s: d[s] + u*int(sub(A,s)) + v*int(sub(B,s)) for s in F}

# An exact linear certificate generator: every return value is >=0
# by summing disjoint lower demands on a single flat interval.
def pack(U, G, *S):
    assert U in F and G in F and all(s in F and s not in (U,G)
                                     and sub(U,s) and sub(s,G) for s in S)
    assert all(x & y & ~U == 0 for x,y in combinations(S,2))
    return h[G] + (len(S)-1)*h[U] - sum(h[s] for s in S)

def inside(l, t):
    C = next((C for C in (A,B) if sub(C,t)), None)
    if C is None or C == l: z = pack(0,t,l)
    else: z = pack(l&C,t,l,C)
    assert sp.expand(z - (d[t]-d[l])) == 0
    return z

counts = Counter()
upper = {}
for t in H:
    C = next((C for C in (A,B) if sub(C,t)), None)
    if C is not None:
        K = B if C==A else A
        z = pack(t&K,E,t,K)
        key = "marked plane"
    elif not (t & (A|B)):
        z = pack(0,E,A,B,t)
        key = "plane disjoint from both"
    else:
        C,K = (A,B) if t&A else (B,A)
        p = C&t
        T = join(p,K)
        assert p in pts and T in H
        l = T&t
        if l == p:
            z = pack(p,E,C,T,t) + pack(0,T,K)
            key = "plane, point meet"
        else:
            assert l in L
            J = join(C,l)
            z = pack(l,E,t,T,J) + inside(l,T) + inside(l,J)
            key = "plane, line meet"
    assert sp.expand(z - (2-d[t])) == 0
    upper[t] = z
    counts[key] += 1
for l in L:
    if l in (A,B): continue
    if not (l & (A|B)):
        z = pack(0,E,l,A,B)
        key = "line disjoint from both"
    else:
        C = A if l&A else B
        t = join(l,C)
        z = upper[t] + inside(l,t)
        key = "line meeting a mark"
    assert sp.expand(z - (2-d[l])) == 0
    assert sp.expand(pack(0,l,*(p for p in pts if p&l)) - d[l]) == 0
    counts[key] += 1
for l in L:
    for t in inc[l]: inside(l,t)
print("certified residual upper bounds:", sorted(counts.items()))
print("certified residual monotonicity on line/plane incidences:", sum(map(len,inc.values())))

# Verify the unbounded Euler expansion as a formal identity with a distinct
# arbitrary indeterminate for EVERY residual coordinate, before ternarity.
def C2(n): return n*(n-1)/2
def C3(n): return n*(n-1)*(n-2)/6
P = C3(h[E]-1) - sum(C3(h[t]) for t in H)
for l in L:
    k = len(inc[l])-1
    delta = h[E]+k*h[l]-sum(h[t] for t in inc[l])
    P += (1-delta)*C2(h[l]) + k*C3(h[l])
def m(C):
    return (sum(C2(d[t]) for t in H if sub(C,t)) +
            sum(C2(d[l]) for l in L if l not in (A,B) and join(l,C)==E))
error = sp.expand(P - P.subs({u:0,v:0}) - u*v + u*m(A) + v*m(B))
print("formal Euler expansion error in", len(set(h.values())), "height expressions:", error)
assert error == 0
```
