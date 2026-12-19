```python
from itertools import permutations, product, combinations
from functools import reduce
from math import gcd, lcm
import numpy as np
import sympy as S
from scipy.optimize import linprog
from fractions import Fraction

# h(flat) in coordinates (a,m,u,v,w,s,t,z); divisor coefficient is -h
# in the exceptional basis, and h(E)=a.
names = "a m u v w s t z".split()
unit = [S.eye(8).col(i) for i in range(8)]
zero = S.zeros(8,1)
E, X, Y = 4095, 127, 4095 ^ 127
def bits(x):
    return [i for i in range(12) if (x >> i) & 1]
def mask(I):
    return sum(1 << i for i in set(I))
def edge(i,j):
    return (i-j)%5 in (1,4)
h = {0:zero, E:unit[0], X:unit[4], Y:5*unit[1]}
rk = {0:0, E:4, X:3, Y:3}
def add(f,r,v):
    rk[f],h[f] = r,v
for i in range(12):
    add(1<<i,1,zero)
for i,j in combinations(range(7),2):
    f = mask([i,j,((i+1)^(j+1))-1])
    add(f,2,unit[2])
    for y in range(7,12):
        add(f | (1<<y),3,unit[5])
for i,j in combinations(range(7,12),2):
    f = mask([i,j])
    add(f,2,2*unit[1] if edge(i,j) else zero)
    for x in range(7):
        add(f | (1<<x),3,unit[6 if edge(i,j) else 7])
for x,y in product(range(7),range(7,12)):
    add(mask([x,y]),2,unit[3])

group = []
for p,q,r in permutations(range(1,8),3):
    if p^q == r:
        continue
    f = tuple(((p if j&1 else 0) ^ (q if j&2 else 0) ^
               (r if j&4 else 0))-1 for j in range(1,8))
    for k,d in product(range(5), (1,-1)):
        group.append(f+tuple(7+(k+d*j)%5 for j in range(5)))
image = {F:[mask(g[i] for i in bits(F)) for g in group] for F in rk}
def primitive(v):
    den = lcm(*(int(x.q) for x in v))
    row = tuple(int(den*x) for x in v)
    div = reduce(gcd, row, 0)
    return tuple(x//div for x in row) if div else None

# Each flag separates into intervals. On [A,B] assign a total mass
# h(B)-h(A) to its atoms; sums over intermediate flats G must be
# >= h(G)-h(A). Average atom masses over the interval stabilizer.
# Enumerate the dual LP vertices exactly (atom masses are unrestricted).
rows,seen = set(),set()
for A,B in product(rk, repeat=2):
    if A&B != A or rk[B]-rk[A]<2 or (A,B) in seen:
        continue
    seen.update(zip(image[A],image[B]))
    stab = [i for i,(a,b) in enumerate(zip(image[A],image[B])) if (a,b)==(A,B)]
    interior = [G for G in rk if A!=G!=B and A&G==A and G&B==G]
    atoms = {G for G in interior if rk[G]==rk[A]+1}
    orbs = []
    while atoms:
        T = next(iter(atoms))
        O = {image[T][i] for i in stab}
        orbs.append(O)
        atoms -= O
    n = S.Matrix([len(o) for o in orbs])
    rr = list({(tuple(sum(T&G==T for T in o) for o in orbs),
                tuple(h[G]-h[A])) for G in interior})
    dim = len(orbs)
    for inds in combinations(range(len(rr)),dim):
        C = S.Matrix([rr[i][0] for i in inds]).T
        if not C.det():
            continue
        v = C.inv()*n
        if min(v)<0:
            continue
        form = h[B]-h[A]-sum((v[j]*S.Matrix(rr[i][1]) for j,i in enumerate(inds)),zero)
        f = primitive(form)
        if f:
            rows.add(f)

# Use floating LP only to propose deletions; each deletion must have
# an exact nonnegative rational certificate in terms of remaining rows.
keep = sorted(rows)
for f in sorted(rows):
    other = [r for r in keep if r!=f]
    sol = linprog(np.ones(len(other)), A_eq=np.array(other).T,
                  b_eq=f, bounds=(0,None),method="highs")
    if sol.success:
        cert = [(Fraction(float(x)).limit_denominator(10**6),r)
                for x,r in zip(sol.x,other) if x>1e-10]
        if all(x>=0 for x,r in cert) and all(
            sum(x*r[j] for x,r in cert)==f[j] for j in range(8)):
            keep.remove(f)
print("Flat counts:", [sum(r==i for r in rk.values()) for i in range(5)])
print("Exact interval inequalities:",len(rows),"after certified pruning:",len(keep))
print("Coordinates",names,"; each row dotted with the parameters must be >= 0")
for r in keep:
    print(*r)
```
