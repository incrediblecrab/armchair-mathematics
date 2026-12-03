```python
from itertools import combinations
from collections import Counter
import sympy as sp

E = 255
P = [17 << i for i in range(4)]
X = P[1] | P[3]
cycle = [(1 << j) | (1 << ((j+1) % 8)) for j in range(8)]
path = [P[1] | P[0], P[0] | P[2], P[2] | P[3]]
four = {s for s in range(256) if s.bit_count() == 4}
bad = {P[i] | P[j] for i,j in combinations(range(4),2) if (i,j) != (1,3)}
bases = four - bad
sub = lambda A,B: A & B == A

# Test whether coalescing the four zero-height triples in X produces a
# characteristic-zero realization that preserves both nefness and P(t).
U = sp.Matrix([[1, j%4, (j%4)**2, (j%4)**3 + 10*(j//4)] for j in range(8)]).T
det = {sum(1 << j for j in J): U[:,list(J)].det() for J in combinations(range(8),4)}
bases2 = {s for s,d in det.items() if d}
assert bases - bases2 == {X} and not (bases2 - bases)
print("rational realization, rows:", U.tolist(), "lost basis:", X, "basis counts:", len(bases), len(bases2))

def lattice(bs):
    r = [max((s & B).bit_count() for B in bs) for s in range(256)]
    F = {s for s in range(256) if all(r[s | 1<<i] > r[s] for i in range(8) if not s >> i & 1)}
    I = {(A,B):{G for G in F if A != G != B and sub(A,G) and sub(G,B)}
         for A in F for B in F if A != B and sub(A,B)}
    return r,F,I

r,F,I = lattice(bases)
u,J,K = lattice(bases2)
assert F-J == {X ^ (1<<j) for j in range(8) if X >> j & 1} and J-F == {X}
assert not any(sub(s,X) for s in cycle+path)
print("lost flats:",sorted(F-J), "new flat:",sorted(J-F), "strict interval counts:",len(I),len(K))

# Universal witness transfer, assuming w=0 on the proper subsets of X
# and giving the new flat X height zero. No assumptions on other heights.
types = Counter()
for (A,B),mid in K.items():
    if B == X:
        assert all(sub(G,X) for G in {A,B}|mid)
        types["zero vector"] += 1
    elif A == X:
        assert B == E and not mid
        types["any vector with prescribed total"] += 1
    else:
        old = I[A,B]
        if mid <= old:
            types["copy old interval witness"] += 1
        else:
            assert mid-old == {X} and B == E and sub(A,X)
            # Old tests at A+e certify lambda_e >= 0 for each e in X-A.
            # Their sum is precisely the one additional new inequality.
            for j in range(8):
                if (X^A) >> j & 1:
                    G = A | (1<<j)
                    assert G in old and G != X and sub(G,X)
            types["copy witness; sum old singleton increments"] += 1
print("exact transfer certificates by interval type:",dict(types))

a,t = sp.symbols("a t")
def w(s):
    if s == E: return a
    if sub(s,X) or r[s] <= 1: return sp.Integer(0)
    return sp.Symbol("w"+str(s))
def C2(n): return n*(n-1)/2
def C3(n): return n*(n-1)*(n-2)/6
def poly(F,r):
    L = sorted(s for s in F if r[s]==2)
    H = sorted(s for s in F if r[s]==3)
    Q = C3(t*a-1) - sum(C3(t*w(h)) for h in H)
    for l in L:
        hs = [h for h in H if sub(l,h)]
        b = t*w(l)
        Q -= (t*(a-sum(map(w,hs)))-1)*C2(b) + 2*(len(hs)-1)*C3(b+1)
    return Q
diff = poly(F,r) - poly(J,u)
assert sp.expand(diff) == 0
print("symbolic P_M(t)-P_realizable(t):",sp.expand(diff),
      "free proper-flat heights:",len({w(s) for s in F if s != E and w(s)!=0}))
print("6P(t) for seed:",sp.factor(6*(C3(2*t-1)-3*C3(t))))
```
