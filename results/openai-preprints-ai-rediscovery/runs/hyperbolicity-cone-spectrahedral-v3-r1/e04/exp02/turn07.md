```python
from itertools import combinations
from collections import Counter
from math import gcd, prod
from fractions import Fraction
import sympy as sp

E = frozenset(range(1, 9))
def subs(S, k):
    return [frozenset(I) for I in combinations(sorted(S), k)]

A, B, C, D = [frozenset((i,i+1)) for i in (1,3,5,7)]
bad = {A|B, A|C, A|D, B|C, B|D}
p = Counter({I:1 for I in subs(E,4) if I not in bad})

def prim(q):
    d = gcd(*q.values())
    return Counter({M:c//d for M,c in q.items()})

def lead(q,S):
    r = max(len(M&S) for M in q)
    out = Counter()
    for M,c in q.items():
        if len(M&S) == r:
            out[M-S] += c
    return prim(out)

def deriv(q,W):
    return prim(Counter({M-W:c for M,c in q.items() if W <= M}))

def degree(q):
    d, = {len(M) for M in q}
    return d

# Determinant factors for the direct sum of the eight Turn 3 pencils.
# Each singleton Schur complement is F_i/Q. Each lower block has
# det(D_G) = 2Q h_G^(k-2), with h_G = partial_g Q for g in G.
factors = Counter()
for P in (A,B,C,D):
    rest = E-P
    groups = {frozenset(j for j in rest if i==j or P|{i,j} in bad) for i in rest}
    Q = deriv(p,P)
    for i in P:
        factors[frozenset({i})] += 1
        factors[P] += sum(map(len,groups))-1
        for G in groups:
            g = min(G)
            H = P|{g}
            assert deriv(p,H) == Counter({frozenset({j}):1 for j in rest-G})
            factors[H] += (len(groups)-2)*len(G)

minors = {T:deriv(p,T) for T in factors}
N = sum(k*degree(minors[T]) for T,k in factors.items())
assert N == 176
# Also confirm the strict separator using just the determinant factors:
# all factors are affine along the segment from 1 to this point.
x = {i:Fraction(-11,10) if i==1 else Fraction(1) for i in E}
def ev(q):
    return sum(c*prod(x[j] for j in M) for M,c in q.items())
assert all(ev(q)>0 for q in minors.values())
print("p at strict separator:", ev(p))

# For M(1_S) PSD, the leading coefficient in R of det M(x+R*1_S)
# is a positive constant times det of the compression to its kernel.
# Check every factor there is a NONZERO iterated derivative of q_S
# up to positive scaling; also check q_S itself occurs for every S.
t = sp.symbols("t")
def at_v(q):
    v = {7:1, 8:-1}
    f = sum(c*sp.prod(t-v.get(j,0) for j in M) for M,c in q.items())
    return sp.Poly(f,t).monic().as_expr()

hist = Counter()
checked = 0
for k in range(1,9):
    for S in subs(E,k):
        q = lead(p,S)
        dim = 0
        spec = Counter()
        for T,n in factors.items():
            h = lead(minors[T],S)
            assert h == lead(p,S|T)
            w = degree(q)-degree(h)
            assert any(deriv(q,W)==h for W in subs(T-S,w))
            if len(T)==1 and T <= S:
                assert h==q
            dim += n*degree(h)
            if S in (A,C) and degree(h):
                spec[at_v(h)] += n
            checked += 1
        hist[(4-degree(q),dim)] += 1
        if S in (A,C):
            print("S =",sorted(S),"monic compressed characteristic factors at v:",dict(spec))

print("pencil size:",N,"nonempty subsets:",sum(hist.values()),"factor checks:",checked)
print("(matroid rank, kernel dimension): subset counts", sorted(hist.items()))
```
