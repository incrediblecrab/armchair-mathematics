```python
from itertools import product
from collections import Counter
import sympy as sp

X, u, v, w, a, g, h = sp.symbols("X u v w a g h")
f = [g, h]
for z in (-1-a, a, 1, -1-u, u, 1):
    f.append(sp.expand(X*f[-1] + z*f[-2]))
assert sp.expand(f[-1] - X**3*f[4] - (-1-u)*a*h) == 0

T = sp.eye(2)
for b in (u, v, w):
    for z in (-1-b, b, 1):
        T = (sp.Matrix([[X, z], [1, 0]]) * T).applyfunc(sp.expand)
P = sp.Poly(T.trace(), X)
assert sp.expand(P.as_expr() - X**9 + X**3*(u+v+w+u*v+v*w+w*u)) == 0
print("Symbolic block recurrence verified; trace coefficients:", P.terms())

# Element codes are base-p coefficient lists, constant coefficient first.
# mod lists the nonleading coefficients of a monic field modulus.
def field(p, mod):
    d = len(mod)
    q = p**d
    digits = [tuple(x//p**i % p for i in range(d)) for x in range(q)]
    def encode(c):
        return sum((c[i] % p)*p**i for i in range(d))
    def mul(s, t):
        c = [0]*(2*d-1)
        for i, x in enumerate(s):
            for j, y in enumerate(t):
                c[i+j] += x*y
        for k in range(2*d-2, d-1, -1):
            for i, m in enumerate(mod):
                c[k-d+i] -= c[k]*m
        return encode(c)
    A = [[encode([i+j for i,j in zip(s,t)]) for t in digits] for s in digits]
    M = [[mul(s,t) for t in digits] for s in digits]
    neg = [row.index(0) for row in A]
    inv = [None] + [row.index(1) for row in M[1:]]
    return A, M, neg, inv

def experiment(p, mod):
    A, M, neg, inv = field(p, mod)
    q = len(A)
    U = [x for x in range(q) if x not in (0, neg[1])]

    def graph_test(bs):
        z = [e for b in bs for e in (neg[A[1][b]], b, 1)]
        half = [1]
        for e in z[:-1]:
            half.append(inv[M[e][half[-1]]])
        lam = M[z[-1]][M[half[-1]][half[0]]]
        alpha = half + [M[t][inv[lam] if j%2 == 0 else lam]
                        for j,t in enumerate(half)]
        assert all(alpha)
        L, R = [0]*15, [0]*15
        lefts, rights = set(), set()
        for dx, dy in zip(alpha[::2], alpha[1::2]):
            lefts.add(tuple(L))
            rights.add(tuple(R))
            L = [A[L[0]][dx]] + [0]*14
            for i in range(2, 15):
                rhs = M[R[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][R[i-2]]
                L[i] = A[rhs][neg[R[i]]]
                if i == 2:
                    L[1] = L[2]
            R = [A[R[0]][dy]] + [0]*14
            for i in range(2, 15):
                rhs = M[R[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][R[i-2]]
                R[i] = A[rhs][neg[L[i]]]
        closed = not any(L) and not any(R)
        if closed:
            assert len(lefts) == len(rights) == 9
        return closed, tuple(alpha)

    roots = [x for x in U if A[A[M[x][x]][x]][1] == 0]
    pair_hist, residual_hist = Counter(), Counter()
    N, example = 0, None
    for u,v in product(U, repeat=2):
        s = A[u][v]
        D, E = A[1][s], A[s][M[u][v]]
        curves = (v == neg[A[1][u]], v == neg[M[u][inv[A[1][u]]]], v == inv[u])
        assert sum(curves) in (0,1,3)
        assert (sum(curves) == 3) == (u in roots and v == inv[u])
        count = 0
        for w in U:
            F = A[E][M[D][w]]
            if q == 5:
                residual_hist[F] += 1
            if q <= 9 or (F == 0 and example is None):
                closed, alpha = graph_test((u,v,w))
                assert closed == (F == 0), (q, u, v, w, F, closed)
                if closed and example is None:
                    example = ((u,v,w), alpha)
            count += (F == 0)
        assert count == (len(U) if all(curves) else 0 if any(curves) else 1)
        pair_hist[count] += 1
        N += count
    assert N == (q-2)*(q-5) + q*len(roots)
    print(f"q={q}: H={len(roots)}, N={N}, completions-per-pair histogram={dict(sorted(pair_hist.items()))}")
    if q == 5:
        print("  F residues on all 27 triples:", sorted(residual_hist.items()))
    if q in (4,7,25,125):
        print(f"  modulus lower coefficients={mod}, (block parameters, Eq.(1)-verified type)={example}")

for p, mod in [(2,[1,1]), (5,[0]), (7,[0]), (2,[1,1,0]), (3,[1,0]),
               (11,[0]), (13,[0]), (2,[1,1,0,0]), (5,[2,0]), (5,[1,1,0])]:
    experiment(p, mod)
```
