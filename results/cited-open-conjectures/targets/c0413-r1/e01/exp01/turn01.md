```python
from itertools import permutations, product
from math import gcd
from collections import Counter
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

G = [p for p in permutations(range(5))
     if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
idx = {p:i for i,p in enumerate(G)}
def compose(p, q):
    return tuple(p[j] for j in q)
M = [[idx[compose(p,q)] for q in G] for p in G]
inv = [row.index(0) for row in M]
conj = [[M[M[t][x]][inv[t]] for x in range(60)] for t in range(60)]
def cyclic(g):
    h, H = g, [0]
    while h:
        H.append(h)
        h = M[h][g]
    return tuple(sorted(H))
S = sorted({cyclic(g) for g in range(60) if len(cyclic(g)) == 5})
assert len(S) == 6
act = [[S.index(tuple(sorted(conj[t][g] for g in H))) for H in S]
       for t in range(60)]
def move(t, w):
    return tuple(w[i] for i in act[inv[t]])
def orbits(C):
    return sorted({tuple(sorted({act[t][i] for t in C})) for i in range(6)})
def name(g):
    return ''.join(str(i+1) for i in G[g])

V = [g for g in range(60) if G[g][4] == 4 and M[g][g] == 0]
pairs = orbits(V)
assert len(V) == 4 and list(map(len,pairs)) == [2,2,2]
first = tuple(next(v for v,O in zip((1,0,-1),pairs) if i in O) for i in range(6))
print("Sylow coordinates, one generator each (one-line, 1-based):",
      [name(H[1]) for H in S])
print("Klein four:", [name(g) for g in V], "orbits (0-based):", pairs)

# At a class representative r, each coefficient functional is invariant
# under C_G(r). Orbit sums span these functionals on W, with sum zero.
blocks, covered = [], set()
for r in range(60):
    if r in covered:
        continue
    transport = {}
    for t in range(60):
        transport.setdefault(conj[t][r], t)
    covered.update(transport)
    C = [t for t in range(60) if conj[t][r] == r]
    O = orbits(C)[:-1]
    if O:
        positions = sorted(transport)
        masks = [[[act[transport[g]][i] for i in o] for o in O] for g in positions]
        blocks.append((positions, masks))
assert len(covered) == 60

def lattice(w):
    columns = []
    for pos, masks in blocks:
        E = s.Matrix([[sum(w[i] for i in mask) for mask in row] for row in masks])
        independent = E.columnspace()
        if not independent:
            continue
        E = s.Matrix.hstack(*independent)
        # E*c is integral iff c pairs integrally with the row lattice of E.
        H = hermite_normal_form(E.T)
        L = E * H.inv().T
        assert all(z.is_Integer for z in L)
        for col in L.columnspace():
            b = [0]*60
            for g,z in zip(pos,col):
                b[g] = int(z)
            columns.append(b)
    return s.Matrix(columns).T

def smith(A):
    D = smith_normal_form(A, domain=s.ZZ)
    return tuple(abs(int(D[i,i])) for i in range(min(D.shape)) if D[i,i])

def solve(A, w):
    # Carry the domain basis along through column Hermite reduction.
    T = hermite_normal_form(s.eye(A.cols).col_join(A))
    D = T[A.cols:, :]
    J = [j for j in range(T.cols) if any(D[:,j])]
    x = D[:,J].gauss_jordan_solve(w)[0]
    c = T[:A.cols,J]*x
    assert A*c == w and all(z.is_Integer for z in c)
    return tuple(map(int,c))

def verify(u):
    # Independent of the tables above: z=y*x*y^-1 iff z[y[i]]=y[x[i]].
    square = dict.fromkeys(G, 0)
    for x,a in zip(G,u):
        for y,b in zip(G,u):
            z = [None]*5
            for i in range(5):
                z[y[i]] = y[x[i]]
            square[tuple(z)] += a*b
    assert any(u) and sum(u) == 0 and all(square[g] == a for g,a in zip(G,u))
    return [square[g] for g in G]

def candidates():
    seen = set()
    for w in (first, *product(range(-2,3), repeat=6)):
        if sum(w) or gcd(*w) != 1 or w in seen:
            continue
        orbit = {move(t,w) for t in range(60)}
        seen.update(orbit)
        seen.update(tuple(-a for a in v) for v in orbit)
        yield w

stats = Counter()
for n,w in enumerate(candidates(), 1):
    B = lattice(w)
    A = s.Matrix([move(t,w) for t in range(60)]).T * B
    target = s.Matrix(w)
    d, extended = smith(A), smith(A.row_join(target))
    stats[(d,extended)] += 1
    if n == 1 or d == extended:
        print("trial", n, "w", w, "lattice rank", B.cols,
              "action columns", A.T.tolist(), "Smith", d, "augmented Smith", extended)
    if d != extended:
        continue
    c = solve(A,target)
    rows = [tuple(map(int,B[i,:])) for i in range(60)]
    def coeffs(c):
        return tuple(sum(x*y for x,y in zip(row,c)) for row in rows)
    def score(c):
        u = coeffs(c)
        return (sum(x != 0 for x in u), sum(map(abs,u)), max(map(abs,u)))
    # Look for a more readable certificate without bounding the membership test.
    acols = [tuple(map(int,A[:,j])) for j in range(A.cols)]
    initial = c
    for v in product(range(-3,4), repeat=B.cols):
        if all(sum(x*col[i] for x,col in zip(v,acols)) == w[i] for i in range(6)):
            if score(v) < score(c):
                c = v
    u = coeffs(c)
    square = verify(u)
    print("basis coordinates:", c, "initial solution:", initial)
    print("nonzero coefficients (one-line permutation, coefficient):",
          [(name(g),a) for g,a in enumerate(u) if a])
    print("square in lexicographic A5 order:", square)
    print("augmentation:", sum(u), "nonzero coordinates:", sum(x != 0 for x in u),
          "residual:", dict(Counter(a-b for a,b in zip(square,u))))
    break
else:
    print("No integral hit in the specified search.")
print("Smith-pair counts:", dict(stats))
```
