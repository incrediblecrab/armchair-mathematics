```python
from itertools import combinations, permutations
from math import gcd, lcm
from functools import reduce
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Find an explicit labeling of Ringel's input, with an exact
# nonstretchability certificate, before performing the rank-four extensions.
T = list(combinations(range(1, 10), 3))
idx = {t: i for i, t in enumerate(T)}

def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3]
                 for i in range(3))

def primitive(a):
    d = reduce(gcd, a)
    return tuple(x//d for x in a)

def signed_index(t):
    return idx[tuple(sorted(t))], (-1)**sum(x > y for x, y in combinations(t, 2))

relations = []
for p in range(1, 10):
    for a,b,c,d in combinations([i for i in range(1,10) if i != p], 4):
        terms = []
        for u,v,w,x,s in [(a,b,c,d,1), (a,c,b,d,-1), (a,d,b,c,1)]:
            i,e = signed_index((p,u,v))
            j,f = signed_index((p,w,x))
            terms.append((i,j,s*e*f))
        relations.append(terms)

def certificate(chi, zero):
    # A row expresses log|[i][j]| - log|[k][l]| > 0.
    # A nonnegative integer dependence among rows disproves realizability.
    rows, names, tied = [], [], []
    for rel in relations:
        signs = [s*chi[i]*chi[j] for i,j,s in rel]
        assert abs(sum(signs)) == 1, "not a uniform chirotope"
        big = signs.index(-sum(signs))
        i,j,_ = rel[big]
        for small in range(3):
            if small == big:
                continue
            k,l,_ = rel[small]
            u,v,_ = rel[3-big-small]
            row = np.zeros(len(T), dtype=np.int16)
            row[i] += 1
            row[j] += 1
            row[k] -= 1
            row[l] -= 1
            if not ({i,j,k,l} & zero) and {u,v} & zero:
                tied.append(len(rows))
            rows.append(row)
            names.append((i,j,k,l))
    rows = np.array(rows)
    for subset in [tied, list(range(len(rows)))]:
        A = rows[subset]
        result = linprog(np.zeros(len(A)),
                         A_eq=np.vstack([A.T, np.ones(len(A))]),
                         b_eq=[0]*len(T)+[1], bounds=(0,None), method="highs")
        if not result.success:
            continue
        support = np.flatnonzero(result.x > 1e-8)
        f = [Fraction(float(result.x[h])).limit_denominator(10**7) for h in support]
        den = lcm(*(x.denominator for x in f))
        weights = [int(x*den) for x in f]
        assert all(w > 0 for w in weights)
        assert all(sum(w*int(A[h,t]) for w,h in zip(weights,support)) == 0
                   for t in range(len(T)))
        return [(w, *(T[t] for t in names[subset[h]])) for w,h in zip(weights,support)]

def search():
    for upper in [(1,4,11), (0,1,9), (0,7,10)]:
        for ds in permutations(upper):
            P = [None] + [(x,0,1) for x in (0,2,7)] + [(x,1,1) for x in ds]
            for a,b,c,d in [(1,5,2,4), (1,6,3,4), (2,6,3,5)]:
                P.append(primitive(cross(cross(P[a],P[b]), cross(P[c],P[d]))))
            brackets = [sum(x*y for x,y in zip(P[a],cross(P[b],P[c]))) for a,b,c in T]
            zero = [i for i,n in enumerate(brackets) if n == 0]
            if len(zero) != 9:
                continue
            gradient = []
            for t in zero:
                a,b,c = T[t]
                row = [0]*27
                for u,v,w in [(a,b,c),(b,c,a),(c,a,b)]:
                    row[3*u-3:3*u] = cross(P[v],P[w])
                gradient.append(row)
            dep = sp.Matrix(gradient).T.nullspace()
            if len(dep) != 1 or 0 in dep[0]:
                continue
            for polarity in (1,-1):
                chi = [(x>0)-(x<0) for x in brackets]
                for i,x in zip(zero,dep[0]):
                    chi[i] = polarity*int(sp.sign(x))
                cert = certificate(chi, set(zero))
                if cert:
                    print("Pappus points 1..9:", P[1:])
                    print("resolved triples:", [(T[i],chi[i]) for i in zero])
                    print("H lexicographic triple signs:", ''.join('+' if s>0 else '-' for s in chi))
                    print("Strict bracket-product inequalities: (weight,i,j,k,l) means |[i][j]|>|[k][l]|.")
                    for item in cert:
                        print(item)
                    print("Exact weighted exponent sum: zero. All rank-three sign axioms passed.")
                    return
    print("No bracket-product certificate found for these resolutions.")

search()
```
