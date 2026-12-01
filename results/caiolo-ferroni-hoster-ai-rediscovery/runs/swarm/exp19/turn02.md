```python
from functools import cache
from itertools import product
from sympy import Matrix, Poly, ZZ, symbols

def augmented_recurrence(ranks, edges):
    F = [[0]*7 for _ in ranks]
    F[0][0] = 1
    for i, row in enumerate(edges):
        for j, weight in row:
            gap = ranks[j] - ranks[i]
            w = -(-1)**gap * weight
            for k in range(ranks[i]+1):
                c = w*F[i][k]
                for h in range(k, k+gap+1):
                    F[j][h] += c
    H = [0]*7
    for r, f in zip(ranks, F):
        for k in range(r+1):
            H[k+6-r] += (-1)**(6-r)*f[k]
    assert H[6] == 0 and H[:6] == H[:6][::-1]
    return H[:6]

# Enumerate the binary matroid by its rank oracle, without filtering old flats by type.
@cache
def extend(space, v):
    return space | frozenset(a ^ v for a in space)

def span_table(d):
    spaces = [frozenset([0])]
    for mask in range(1, 1 << (2**d-1)):
        bit = mask & -mask
        spaces.append(extend(spaces[mask ^ bit], bit.bit_length()))
    return [(len(V).bit_length()-1, 1 in V and 2 in V) for V in spaces]

U, V = span_table(3), span_table(4)
@cache
def rank(mask):
    r, a = U[mask & 127]
    t, b = V[mask >> 7]
    return r+t-int(a and b)

E = (1 << 22)-1
@cache
def closure(mask):
    r = rank(mask)
    return mask | sum(1 << i for i in range(22)
                      if not (mask >> i & 1) and rank(mask | (1 << i)) == r)

levels = [{0}]
for k in range(6):
    levels.append({closure(F | (1 << i)) for F in levels[-1]
                   for i in range(22) if not (F >> i & 1)})
assert levels[-1] == {E}
flats = [F for level in levels for F in sorted(level)]
H = augmented_recurrence([rank(F) for F in flats],
                         [[(j,1) for j,G in enumerate(flats) if F != G and F & G == F]
                          for F in flats])
marked = 7 | (7 << 7)
print("binary flats by rank:", list(map(len, levels)))
print("marked rank, lines below, hyperplanes above:", rank(marked),
      sum(F & marked == F for F in levels[2]), sum(F & marked == marked for F in levels[5]))
print("binary H coefficients from incidence inversion:", H)

# Interpolate independently using the augmented recurrence on orbit totals.
states = sorted((u for u in product(range(3),range(2),range(3),range(3)) if u[0]+u[2] != 3),
                key=lambda u: sum(u)-int(u[0]+u[2]==4))
ranks = [sum(u)-int(u[0]+u[2]==4) for u in states]
@cache
def gauss(n,k,v):
    if k==0 or k==n:
        return 1
    return gauss(n-1,k-1,v) + v**k*gauss(n-1,k,v)

def gamma(a,b):
    edges = [[] for _ in states]
    for i,u in enumerate(states):
        for j,v in enumerate(states):
            if i==j or any(x>y for x,y in zip(u,v)):
                continue
            w = 1
            for h,p in enumerate((a,b)):
                m,n = u[2*h:2*h+2]
                M,N = v[2*h:2*h+2]
                w *= gauss(2-m,M-m,p)*gauss(1+h-n,N-n,p)*p**((2-M)*(N-n))
            edges[i].append((j,w))
    H0,H1,H2,*_ = augmented_recurrence(ranks,edges)
    A,B = H0,H1-5*H0
    return A,B,H2-10*A-3*B

Q, S = [2,3,4,5], [2,3,4,5,7,8,9]
grid = {(a,b): gamma(a,b) for a,b in product(Q,S)}
A,B,C = grid[2,2]
assert H[:3] == [A,5*A+B,10*A+3*B+C]
q,s = symbols("q s")
L = Matrix([[a**i for i in range(4)] for a in Q]).inv()
R = Matrix([[b**i for i in range(7)] for b in S]).inv().T
gs = []
for k in range(3):
    K = L*Matrix([[grid[a,b][k] for b in S] for a in Q])*R
    gs.append(Poly.from_dict({(i,j):K[i,j] for i,j in product(range(4),range(7))},(q,s),domain=ZZ))
    print("gamma",k,"rows indexed by q-degree, entries ascending in s:", K.tolist())
A,B,C = gs
D = B**2-4*A*C
for i in range(7):
    row = [D.coeff_monomial(q**i*s**j) for j in range(13)]
    print("D q-degree",i,"nonzeros, min nonzero:",sum(c!=0 for c in row),min(c for c in row if c))
for var in (q,s):
    other = s if var == q else q
    polys = [Poly(p.as_expr().subs(var,2),other) for p in [A,B,C,D]]
    print(str(var)+"=2 strip: leading coefficients A,B,C,D", [p.LC() for p in polys])
print("joint leading coefficients A,B,C,D:",
      [p.coeff_monomial(q**3*s**6) for p in gs]+[D.coeff_monomial(q**6*s**12)])
```
