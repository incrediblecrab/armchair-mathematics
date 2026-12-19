```python
from itertools import combinations
from functools import reduce
from math import gcd, lcm
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Find Ringel's uniform orientation by resolving a Pappus configuration.
# Certify nonstretchability by a product of strict bracket inequalities.
T = list(combinations(range(9), 3))
idx = {v: i for i, v in enumerate(T)}
def bracket(i, a, b):
    v = (i, a, b)
    return idx[tuple(sorted(v))], (-1)**sum(x > y for x, y in combinations(v, 2))

relations = []
for i in range(9):
    for a,b,c,d in combinations([j for j in range(9) if j != i], 4):
        terms = []
        for u,v,w,z,sg in [(a,b,c,d,1),(a,c,b,d,-1),(a,d,b,c,1)]:
            j,s = bracket(i,u,v)
            k,t = bracket(i,w,z)
            terms.append((j,k,s*t*sg))
        relations.append(terms)

def primitive(v):
    return v // reduce(gcd, map(abs, map(int, v)))

def find_ringel(xs, us):
    P = [np.array([v,0,1], dtype=np.int64) for v in xs]
    P += [np.array([v,1,1], dtype=np.int64) for v in us]
    for i,j in [(0,1),(0,2),(1,2)]:
        P.append(primitive(np.cross(np.cross(P[i],P[j+3]), np.cross(P[j],P[i+3]))))
    base = [int(np.sign(np.cross(P[i],P[j]) @ P[k])) for i,j,k in T]
    Z = [i for i in range(84) if base[i] == 0]
    if len(Z) != 9:
        return False

    # The unique dependence of the nine incidence differentials suggests
    # the two resolution patterns to test; it is not the final certificate.
    grad = np.zeros((9,9,3), dtype=np.int64)
    for row,h in enumerate(Z):
        i,j,k = T[h]
        for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
            grad[row,a] = np.cross(P[b], P[c])
    ker = sp.Matrix(grad.reshape(9,27).T).nullspace()
    if len(ker) != 1 or any(v == 0 for v in ker[0]):
        return False

    for orient in [1,-1]:
        signs = base[:]
        for h,v in zip(Z,ker[0]):
            signs[h] = orient * int(sp.sign(v))
        constraints = []
        for terms in relations:
            S = [signs[j]*signs[k]*s for j,k,s in terms]
            assert abs(sum(S)) == 1, "invalid three-term chirotope relation"
            big = S.index(-sum(S))
            for small in range(3):
                if small != big:
                    constraints.append((terms[big][:2],terms[small][:2]))
        for local in [True,False]:
            pairs = [(a,b) for a,b in constraints
                     if not local or all(base[j] for j in a+b)]
            D = np.zeros((84,len(pairs)), dtype=np.int64)
            for col,(a,b) in enumerate(pairs):
                for j in a: D[j,col] += 1
                for j in b: D[j,col] -= 1
            sol = linprog(np.zeros(len(pairs)), A_eq=np.vstack((D,np.ones(len(pairs)))),
                          b_eq=[0]*84+[1], bounds=(0,None), method="highs")
            if not sol.success:
                continue
            support = np.flatnonzero(sol.x > 1e-8)
            sub = sp.Matrix(D[:,support])
            K = sub.nullspace()
            if len(K) == 1:
                coeff = list(K[0])
            else:
                coeff = [sp.Rational(Fraction(float(sol.x[j])).limit_denominator(10**6))
                         for j in support]
            mult = lcm(*(int(v.q) for v in coeff))
            coeff = [int(mult*v)*int(sp.sign(coeff[0])) for v in coeff]
            assert min(coeff)>0 and sub*sp.Matrix(coeff) == sp.zeros(84,1)
            label = lambda j: ''.join(str(v+1) for v in T[j])
            print("H, lexicographically ordered increasing triples 123 through 789:")
            print(''.join('+' if s>0 else '-' for s in signs))
            print("All 630 signed GP triples passed. Nonrealizability certificate:")
            print("Each row is exponent, larger absolute bracket product, smaller product.")
            for j,c in zip(support,coeff):
                a,b = pairs[j]
                print(c, '*'.join(map(label,a)), '>', '*'.join(map(label,b)))
            print("Multiplying these strict inequalities gives identical monomials.")
            return True
    return False

from itertools import permutations
found = any(find_ringel((0,1,3),u) for v in [(0,2,7),(1,4,9),(-3,2,11)]
            for u in permutations(v))
print("certified nonstretchable uniform H:", found)
```
