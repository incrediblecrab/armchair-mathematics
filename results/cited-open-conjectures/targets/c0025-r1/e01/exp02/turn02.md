```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

X = sp.Symbol("x")
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], dtype=np.int64)
S = [I - np.outer(A[:,i], I[i]) for i in range(4)]
F = np.diag([2,2,1,1]) @ I[::-1]
assert np.array_equal(F @ F, 2*I)
W, words, idx = [I], [""], {I.tobytes(): 0}
for w, word in zip(W, words):
    for i, s in enumerate(S):
        h = w @ s
        if h.tobytes() not in idx:
            idx[h.tobytes()] = len(W)
            W.append(h)
            words.append(word + str(i+1))
seen, reps, z = {}, [], []
for k in range(len(W)):
    if k in seen:
        continue
    j = len(reps)
    reps.append(k)
    todo, seen[k], size = [k], j, 0
    while todo:
        h = todo.pop()
        size += 1
        for i in range(4):
            t = idx[(S[i] @ W[h] @ S[3-i]).tobytes()]
            if t not in seen:
                seen[t] = j
                todo.append(t)
    z.append(len(W)//size)
assert len(W) == 1152 and len(reps) == 11
lev = {seen[0], seen[idx[S[0].tobytes()]]}
targets = [w for k,w in enumerate(W) if seen[k] in lev]

# A lattice R of character rows imposes equations R*t=0 on the
# odd-order points of the algebraic torus. Saturation at 2 is exact.
def hnf(rows):
    if not rows:
        return ()
    H = hermite_normal_form(sp.Matrix(rows).T)
    return tuple(tuple(map(int, col)) for col in H.T.tolist())

@lru_cache(None)
def sat(R):
    residues = {0: (0,0,0,0)}
    for row in R:
        bits = sum((a % 2) << i for i,a in enumerate(row))
        if bits in residues:
            half = tuple((a+b)//2 for a,b in zip(row, residues[bits]))
            return sat(hnf(R + (half,)))
        residues.update({i ^ bits: tuple(a+b for a,b in zip(row,v))
                         for i,v in list(residues.items())})
    return R

@lru_cache(None)
def join(R,T):
    return sat(hnf(R+T))

def det_I_minus_x(M):
    return sum(c*X**i for i,c in enumerate(M.charpoly().all_coeffs()))

def lattice_data(R,M,D):
    if not R:
        return D, 1
    B = sp.Matrix(R).T
    r = len(R)
    subs = list(combinations(range(4), r))
    minors = [B.extract(J,range(r)).det() for J in subs]
    d = gcd(*map(int,minors))
    assert d % 2 == 1
    J = next(J for J,c in zip(subs,minors) if c)
    MB = M.T*B
    U = B.extract(J,range(r)).inv()*MB.extract(J,range(r))
    assert B*U == MB and all(c.is_Integer for c in U)
    free = sp.cancel(D/det_I_minus_x(U))
    if free.subs(X,2) < 0:
        free = -free
    return free, d

data, modulus = {}, 1
for j,k in enumerate(reps):
    w = W[k]
    M = w @ F
    Ms = sp.Matrix(M)
    D = det_I_minus_x(Ms)
    if D.subs(X,2) < 0:
        D = -D
    if j in lev:
        data[j] = (Ms,D,[])
        continue
    wi = np.array(sp.Matrix(w).inv(), dtype=np.int64)
    lattices = set()
    for v in targets:
        # On ker(x*M-I), membership in ker(x*v*F-I) is equivalent
        # to (v*w^-1-I)*t=0. Closing the rows under M leaves the
        # locus unchanged; four powers suffice by Cayley-Hamilton.
        B = v @ wi - I
        blocks = []
        for _ in range(4):
            blocks.extend(map(tuple, B.tolist()))
            B = B @ M
        lattices.add(sat(hnf(tuple(blocks))))
    minima = []
    for R in sorted(lattices, key=lambda a:(len(a),a)):
        if not any(join(T,R) == R for T in lattices if T != R and len(T)<=len(R)):
            minima.append(R)
    coeff = Counter({(): 1})
    for R in minima:
        old = list(coeff.items())
        for T,c in old:
            coeff[join(T,R)] -= c
        coeff = Counter({T:c for T,c in coeff.items() if c})
    terms = []
    for R,c in coeff.items():
        free,d = lattice_data(R,Ms,D)
        modulus = lcm(modulus,d)
        terms.append((R,c,free,d))
    data[j] = (Ms,D,terms)
    print("word, distinct loci, maximal loci, nonzero inclusion-exclusion terms:",
          words[k],len(lattices),len(minima),len(terms))

# The finite torsion of Z^4/R has order d. Its fixed-point factor
# therefore depends only on x mod d. The free factor is |det(1-x*M
# on Q^4/span(R))|, which has constant sign for x>=2.
print("torsion modulus:",modulus)
residues = set()
a = 2
while a % modulus not in residues:
    residues.add(a % modulus)
    delta = 0
    for j,k in enumerate(reps):
        M,D,terms = data[j]
        nr = 0
        for R,c,free,d in terms:
            mult = 1
            if d != 1:
                H = hermite_normal_form((sp.Matrix(R).col_join(a*M-sp.eye(4))).T)
                mult = sp.cancel(abs(H.det())/free.subs(X,a))
                assert mult.is_Integer and 1 <= mult <= d and d % mult == 0
            nr += c*mult*free
        nr = sp.factor(nr)
        if terms:
            print("x mod",modulus,"=",a%modulus,"torus",j,
                  "zero elements per torus:",nr,"of",sp.factor(D))
        delta += nr/(z[j]*D)
    delta = sp.factor(delta)
    gap = sp.factor(delta-sp.Rational(89,325))
    num, den = map(lambda f:sp.Poly(f.subs(X,X+2),X),sp.fraction(gap))
    if den.eval(0)<0:
        num,den = -num,-den
    print("representative x:",a,"delta:",delta.subs(X,a),
          "limit:",sp.limit(delta,X,sp.oo))
    print("gap shifted by 2: numerator coefficient min =",min(num.all_coeffs()),
          "denominator coefficient min =",min(den.all_coeffs()),
          "constant terms =",num.eval(0),den.eval(0))
    assert min(num.all_coeffs())>=0 and min(den.all_coeffs())>=0
    assert num.eval(0)>0 and den.eval(0)>0
    if a==2:
        assert delta.subs(X,2)==sp.Rational(200343287,323749075)
    a *= 2
```
