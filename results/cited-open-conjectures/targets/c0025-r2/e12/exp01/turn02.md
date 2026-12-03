```python
from itertools import combinations
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

q, x = sp.symbols("q x")
I = np.eye(4, dtype=np.int64)
A = sp.Matrix([[0,0,0,1], [2,0,0,-1], [-2,2,0,-1], [0,-2,2,-1]])
gram = A.T * A
S = []
for i in range(4):
    s = I.copy()
    s[i] -= [int(2 * gram[i,j] / gram[i,i]) for j in range(4)]
    S.append(s)

W = [I]
idx = {I.tobytes(): 0}
for w in W:
    for s in S:
        u = w @ s
        if u.tobytes() not in idx:
            idx[u.tobytes()] = len(W)
            W.append(u)
assert len(W) == 1152

def line(v):
    a = tuple(map(int, v))
    return a if next(z for z in a if z) > 0 else tuple(-z for z in a)

short = {line(w[:,3]) for w in W}
axes = {line(v) for v in np.array(2*A.inv(), dtype=np.int64).T}
assert len(short) == 12 and len(axes) == 4
frames = {frozenset(line(w @ v) for v in axes) for w in W}
assert len(frames) == 3 and set.union(*(set(f) for f in frames)) == short

unseen = set(range(len(W)))
rows = []
while unseen:
    j = min(unseen)
    orb = [j]
    unseen.remove(j)
    for k in orb:
        for s in S:
            h = idx[(s @ W[k] @ s).tobytes()]
            if h in unseen:
                unseen.remove(h)
                orb.append(h)
    w = W[j]
    if any(frozenset(line(w @ v) for v in f) == f for f in frames):
        continue
    unused = set(short)
    cycles = []
    while unused:
        a = min(unused)
        cyc = []
        while a in unused:
            cyc.append(a)
            unused.remove(a)
            a = line(w @ a)
        cycles.append(cyc)

    # In a 3-cycle torus, exclude points on a short-root hyperplane.
    # Such a point lies on every hyperplane in that root-line cycle.
    M = sp.Matrix(w)
    T = M.charpoly(q).as_expr()
    safe = T
    torsion = set()
    for k in range(1,len(cycles)+1):
        for sub in combinations(cycles,k):
            L = sp.Matrix.hstack(*(sp.Matrix(v) for cyc in sub for v in cyc))
            snf = smith_normal_form(L, domain=sp.ZZ)
            for d in snf.diagonal():
                if d:
                    n = abs(int(d))
                    torsion.add(n)
                    assert n & (n-1) == 0, (j,sub,n)
            basis = L.columnspace()
            r = len(basis)
            B = sp.Matrix.hstack(*basis,sp.eye(4))
            B = B[:, list(B.rref()[1])]
            Z = B.inv()*M*B
            assert Z[r:,:r] == sp.zeros(4-r,r)
            # q*w-I is invertible on the 2-primary torsion when q is even.
            # On the free quotient its absolute determinant is charpoly(w)(q).
            intersection = Z[r:,r:].charpoly(q).as_expr() if r < 4 else 1
            safe += (-1)**k * intersection
    rows.append((len(orb),sp.factor(T),sp.factor(safe),sorted(torsion)))

assert sum(size for size, *_ in rows) == 384
print("W-class size | torus order | points with no vanishing short root | Smith factors")
for row in rows:
    print(*row, sep=" | ")
B = sp.factor(sum(size*safe/(1152*T) for size,T,safe,_ in rows))
assert B.subs(q,4) == sp.Rational(16842752,53884467)
print("Jordan-fibre bound:", B)
print("q=4,8,16 and limit:", *(B.subs(q,a) for a in (4,8,16)), sp.limit(B,q,sp.oo))
for label, expr in [("excess",B-sp.Rational(89,325)), ("derivative",sp.diff(B,q))]:
    num, den = sp.fraction(sp.factor(expr))
    if den.subs(q,4) < 0:
        num, den = -num, -den
    print(label, "numerator and denominator coefficient signs at q=x+4:")
    for p in (num,den):
        coeffs = sp.Poly(p.subs(q,x+4),x).all_coeffs()
        print("degree",len(coeffs)-1,"all positive",all(c>0 for c in coeffs),
              "constant",coeffs[-1], "leading",coeffs[0])
```
