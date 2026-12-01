```python
from itertools import combinations, permutations, product
from math import comb, prod
import sympy as sp

common = [
    (1232, 806392, 24353692, 108737281, 68511629),
    (1203, 706627, 20364462, 88016522, 54028025),
    (423, 221939, 6137880, 25853147, 15569856),
]
mixed = [
    [(1021, 565673, 15879335, 67380125, 40753967),
     (321, 165971, 4546905, 19006249, 11369834),
     (90, 45887, 1248582, 5192485, 3092747)],
    [(1146, 614717, 16997015, 71350441, 42780596),
     (396, 192137, 5117057, 20980380, 12362182),
     (135, 59849, 1539439, 6174357, 3579029)],
]
U = sp.Symbol("U")
def poly(coeffs):
    return sp.Poly.from_list(coeffs, gens=U, domain=sp.ZZ)

subsets = [s for n in range(1,5) for s in combinations(range(4), n)]
def det_principal(B, s):
    out = poly([0])
    for p in permutations(s):
        inv = sum(a > b for a,b in combinations(p, 2))
        out += (-1)**inv * prod(B[i+j] for i,j in zip(s,p))
    return out

# Coefficients of 2*binom(U,a), by ascending powers of U.
T = [(2,0,0), (0,2,0), (0,-1,1)]
for name, extra in zip(("adjacent", "separated"), mixed):
    C = dict(zip(combinations(range(4), 2), []))
    for (a,b), c in zip(combinations_with_replacement_keys :=
                        [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)], common+extra):
        C[a,b] = C[b,a] = c
    # Q[i,j] is [U^i V^j]4G(3+U,3+V;t), as a quartic in t.
    Q = {(i,j): tuple(sum(T[a][i]*T[b][j]*c[k] for (a,b),c in C.items())
                      for k in range(5))
         for i,j in product(range(3), repeat=2)}
    print(name, "minimum t^4 coefficient among the nine power-basis quartics:",
          min(q[4] for q in Q.values()))
    for p,d,sign in [(-2,1,1), (-1,1,-1), (-1,10,1), (-1,100,-1), (0,1,1)]:
        vals = [sign*sum(q[k]*p**k*d**(4-k) for k in range(5)) for q in Q.values()]
        print("endpoint", (p,d), "sign", sign, "minimum signed cleared coefficient", min(vals))

    for v in (4,8,32,128,512):
        V = v-3
        g = [poly([sum(Q[i,j][k]*V**j for j in range(3)) for i in (2,1,0)])
             for k in range(5)]
        assert all(min(f.all_coeffs()) > 0 for f in g)
        a = g[-1]
        q = g[::-1]
        B = [poly([4])]
        for k in range(1,7):
            b = poly([0])
            for j in range(1,min(4,k-1)+1):
                b -= q[j]*(a**(j-1))*B[k-j]
            if k <= 4:
                b -= k*q[k]*(a**(k-1))
            B.append(b)
        D = [det_principal(B,s) for s in subsets]
        assert D[0] == poly([4])
        assert all(h.degree() == 4*sum(s) for s,h in zip(subsets,D))
        positive = sum(all(c > 0 for c in h.all_coeffs()) for h in D)
        print("v", v, "strictly positive by shifted coefficients", positive, "/ 15",
              "out of", sum(len(h.all_coeffs()) for h in D), "coefficients")
        for s,h in zip(subsets,D):
            if min(h.all_coeffs()) <= 0:
                print("exception: rows", s, "sign at U=0", sp.sign(h.eval(0)),
                      "roots U>=0", h.intervals(inf=0,eps=sp.Rational(1,1000)))
```
