```python
from itertools import combinations as C, permutations
from math import prod
from fractions import Fraction

E0 = tuple(range(1, 10))
E = (0,) + E0
cols = dict(zip(E0, [(0,0,1),(1,0,1),(4,0,1),(2,1,1),(7,1,1),
                     (15,1,1),(7,1,6),(60,4,17),(53,3,11)]))
weights = (1, 2, 3, 5, 7, 11, 13, 17, 19, 23)
signatures = [E0, (-7,8,-9,1,2,3,4,5,6)]
p = 1000000007

def parity(t):
    return (-1)**sum(x > y for i, x in enumerate(t) for y in t[i+1:])

def alternating(table):
    return {t: parity(t)*v for B, v in table.items() for t in permutations(B)}

def det3(i, j, k):
    a,b,c = cols[i]
    d,e,f = cols[j]
    g,h,l = cols[k]
    return a*(e*l-f*h) - b*(d*l-f*g) + c*(d*h-e*g)

def verify(chi, ground, r):
    assert any(chi.values())
    count = 0
    for I in C(ground, r-1):
        for J in C(ground, r+1):
            terms = {(-1)**k * chi.get(I+(j,), 0) * chi[J[:k]+J[k+1:]]
                     for k, j in enumerate(J)}
            assert (1 in terms) == (-1 in terms), (I, J, terms)
            count += 1
    return count

def dual(chi, ground, dual_rank):
    table = {}
    for B in C(ground, dual_rank):
        D = tuple(i for i in ground if i not in B)
        table[B] = parity(B+D) * chi[D]
    return alternating(table)

raw = {B: det3(*B) for B in C(E0, 3)}
assert raw[7,8,9] == 0
raw[7,8,9] = 1
N = alternating({B: (v > 0) - (v < 0) for B, v in raw.items()})
print("N: GP relations checked =", verify(N, E0, 3),
      "retained triples =", [B for B in raw if not N[B]])
Ndual = dual(N, E0, 6)

def lift(signature):
    table = {}
    for B in C(E, 6):
        if B[0] != 0:
            table[B] = Ndual[B]
        else:
            table[B] = next(((1 if e > 0 else -1)*v for e in signature
                             if (v := Ndual.get((abs(e),)+B[1:], 0))), 0)
    M = dual(alternating(table), E, 4)
    orientation = {M[(0,)+B]*N[B] for B in C(E0, 3) if N[B]}
    assert len(orientation) == 1 and 0 not in orientation
    assert all(bool(M[(0,)+B]) == bool(N[B]) for B in C(E0, 3))
    return M

def mask(items):
    return sum(1 << i for i in items)

ALL = mask(E)
def labels(a):
    return tuple(i for i in E if a & (1 << i))

def chambers(M):
    coc = set()
    for I in C(E, 3):
        v = [M.get(I+(i,), 0) for i in E]
        pos = mask(i for i in E if v[i] > 0)
        neg = mask(i for i in E if v[i] < 0)
        if pos | neg:
            coc.update(((pos, neg), (neg, pos)))
    F, U = [], []
    for T in range(1, ALL+1, 2):  # positive at element 0
        covered, at_infinity = 0, False
        for pos, neg in coc:
            if not ((pos & ~T) or (neg & T)):
                covered |= pos | neg
                at_infinity |= not ((pos | neg) & 1)
        if covered == ALL:  # T is a conformal composition of cocircuits
            F.append(T)
            if at_infinity:
                U.append(T)
    return F, U

mon = [prod(weights[i] for i in labels(a)) for a in range(ALL+1)]

def separator_det(topes):
    A = [[mon[x ^ y] for y in topes] for x in topes]
    n, last, sgn = len(A), 1, 1
    for k in range(n-1):
        if not A[k][k]:
            h = next((h for h in range(k+1, n) if A[h][k]), None)
            if h is None:
                return 0
            A[k], A[h] = A[h], A[k]
            sgn = -sgn
        pivot, tail = A[k][k], A[k][k+1:]
        for row in A[k+1:]:
            c = row[k]
            row[k+1:] = [(pivot*x-c*y)//last for x, y in zip(row[k+1:], tail)]
            row[k] = 0
        last = pivot
    return sgn*A[-1][-1]

def flat_data(bases):
    rank = [max((a & b).bit_count() for b in bases) for a in range(ALL+1)]
    assert all(rank[mask(pair)] == 2 for pair in C(E, 2))
    flats = [a for a in range(ALL+1) if all(
        rank[a | (1 << i)] > rank[a] for i in E if not (a >> i) & 1)]
    beta, mu = {}, {}
    for a in flats:
        u = {}
        for b in flats:
            if a & ~b:
                continue
            u[b] = 1 if a == b else -sum(v for h, v in u.items() if not h & ~b)
            s = rank[b]-rank[a]
            beta[a,b] = ((-1)**(s-1)*sum(v*(rank[b]-rank[h]) for h,v in u.items()
                                        if not h & ~b)) if s else 0
        mu[a] = u
    num, den, full = {}, {}, {}
    for a in flats[1:-1]:
        w = beta[0,a]*beta[a,ALL]
        if w:
            if a & 1:
                num[ALL ^ a] = w
            else:
                den[a] = w
        if not a & 1 and beta[0,a]:
            chambers_contraction = sum(abs(v) for v in mu[a].values())
            assert chambers_contraction % 2 == 0
            full[a] = beta[0,a]*(chambers_contraction//2)
    def evaluate(factors):
        return prod((1-mon[a]**2)**w for a,w in factors.items())
    print("RHS numerator (monomial support, exponent):", [(labels(a),w) for a,w in num.items()])
    print("RHS denominator:", [(labels(a),w) for a,w in den.items()])
    print("full determinant factors:", [(labels(a),w) for a,w in full.items()])
    return Fraction(evaluate(num), evaluate(den)), evaluate(full), beta[0,ALL]

results = []
for signature in signatures:
    M = lift(signature)
    print("signature =", signature, "lift GP relations checked =", verify(M, E, 4))
    bases = {mask(B) for B in C(E, 4) if M[B]}
    if not results:
        common_bases = bases
        rhs, full_prediction, beta_M = flat_data(bases)
    else:
        assert bases == common_bases
    F, U = chambers(M)
    print("feasible, bounded, unbounded, beta =", len(F), len(F)-len(U), len(U), beta_M)
    d, u = separator_det(F), separator_det(U)
    J = Fraction(u, d)
    assert d % p and rhs.denominator % p
    print("mod", p, "(det V, det V[U,U], J, RHS) =",
          (d % p, u % p, u*pow(d, -1, p) % p,
           rhs.numerator*pow(rhs.denominator, -1, p) % p))
    print("exact: det V == full product:", d == full_prediction,
          "; det V[U,U] * RHS.den == det V * RHS.num:", u*rhs.denominator == d*rhs.numerator)
    results.append((set(F), set(U), d, u, J))
a, b = results
print("labeled symmetric differences (feasible, unbounded):", len(a[0]^b[0]), len(a[1]^b[1]))
print("exact equalities between liftings (det V, det V[U,U], J):",
      tuple(a[i] == b[i] for i in (2,3,4)))
```
