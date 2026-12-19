```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import sympy as sp

print("Local HW source candidates:",
      [p.name for p in Path(".").iterdir()
       if p.is_file() and any(s in p.name.lower() for s in
                               ("hochst", "welker", "varchenko"))])

def closure(rays):
    rays = set(rays) | {tuple(-x for x in d) for d in rays}
    zero = (0,) * len(next(iter(rays)))
    seen, todo = {zero}, [zero]
    while todo:
        d = todo.pop()
        for c in rays:
            if all(x*y >= 0 for x, y in zip(d, c)):
                f = tuple(x or y for x, y in zip(d, c))
                if f not in seen:
                    seen.add(f)
                    todo.append(f)
    return seen

def extend(covs, classes, signs):
    return {tuple(s*d[i] for i, s in zip(classes, signs)) for d in covs}

def subsets(S):
    for k in range(len(S)+1):
        yield from combinations(S, k)

def matrix(rows, cols, weights):
    return sp.Matrix([[prod(w for w, x, y in zip(weights, p, q) if x != y)
                       for q in cols] for p in rows])

def audit(name, covs, classes, rank, g):
    E = tuple(range(len(classes)))
    rk = lambda S: min(rank, len({classes[i] for i in S}))
    topes = sorted(t for t in covs if 0 not in t)
    flats = defaultdict(list)
    for d in covs:
        J = tuple(i for i in E if d[i] == 0)
        if J:
            flats[J].append(d)

    counts = Counter()
    for t in topes:
        below = [d for d in covs if all(x == 0 or x == y for x, y in zip(d, t))]
        for e in E:
            faces = [d for d in below if d[e] == 0]
            maximum = tuple(t[i] if any(d[i] for d in faces) else 0 for i in E)
            assert maximum in faces
            counts[maximum, e, t[e]] += 1

    exponents, summary = {}, Counter()
    for J, faces in flats.items():
        s = rk(J)
        beta = (-1)**(s-1) * sum((-1)**len(A)*(s-rk(A)) for A in subsets(J))
        outside = tuple(i for i in E if i not in J)
        nt = (-1)**(rank-s) * sum((-1)**(len(A)+rank-rk(J+A))
                                   for A in subsets(outside))
        assert nt == len(faces)
        for d in faces:
            for e in J:
                assert (counts[d, e, 1], counts[d, e, -1]) == (beta, beta), (d, e)
        exponents[J] = nt*beta
        summary[s, beta, nt, nt*beta] += 1

    print(name, "covectors/topes:", len(covs), len(topes))
    print("  (rank J, beta, contraction topes, exponent): number of flats",
          sorted(summary.items()))
    print("  D=0 (+,-) for EVERY e:",
          (counts[(0,)*len(E), g, 1], counts[(0,)*len(E), g, -1]))

    w = list(sp.primerange(2, 100))[:len(E)]
    fac = lambda J: 1-prod(w[i] for i in J)**2
    V = matrix(topes, topes, w)
    expected = prod(fac(J)**m for J, m in exponents.items())
    assert int(V.to_DM().det()) == expected

    w[g] = 0
    pos = [t for t in topes if t[g] == 1]
    neg = [tuple(-x for x in t) for t in pos]
    A = matrix(pos, pos, w)
    assert matrix(neg, neg, w) == A and matrix(pos, neg, w).is_zero_matrix
    surviving = {J:m for J,m in exponents.items() if g not in J and m}
    assert all(m % 2 == 0 for m in surviving.values())
    assert int(A.to_DM().det()) == prod(fac(J)**(m//2) for J,m in surviving.items())
    print("  exact prime-weight central and affine determinants match;",
          "affine block size", len(pos), "affine exponents",
          {J: m//2 for J, m in sorted(surviving.items())})
    return topes

# Contract t in the simple arrangement (t,x,t-x,y,x+y,x-y).
# The resulting rank-two forms are (x,-x,y,x+y,x-y).
normals = [(1,0),(0,1),(1,1),(1,-1)]
sgn = lambda x: (x > 0) - (x < 0)
base = closure([tuple(sgn(a*d-b*c) for c,d in normals) for a,b in normals])
cl = (0,0,1,2,3)
covs = extend(base, cl, (1,-1,1,1,1))
topes = audit("Nonsimple contraction", covs, cl, 2, 0)

# Check the ENTIRE multivariate polynomial, not just its prime evaluation.
# The two antiparallel elements always separate together: u=b0*b1.
u,v,w,z = sp.symbols("u v w z")
effective = (u,1,v,w,z)
V = matrix(topes, topes, effective).to_DM()
factor = (1-(u*v*w*z)**2)**2 * prod((1-a*a)**2 for a in (u,v,w,z))
assert V.det() == V.domain.from_sympy(factor)
print("  multivariate determinant verified:", factor)

# Uniform rank-three Ringel seed from the log, lexicographic increasing triples.
word = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
I = tuple(range(9))
triples = list(combinations(I, 3))
assert len(word) == len(triples)
ch = {}
for triple, c in zip(triples, word):
    for p in permutations(triple):
        inv = sum(p[i] > p[j] for i,j in combinations(range(3),2))
        ch[p] = (1 if c == "+" else -1)*(-1)**inv
chi = lambda *p: ch.get(p, 0)
for a,b in combinations(I,2):
    for J in combinations(I,4):
        S = {(-1)**k * chi(a,b,J[k]) * chi(*(J[:k]+J[k+1:])) for k in range(4)}
        assert S == {0} or {-1,1} <= S
base = closure([tuple(chi(a,b,k) for k in I) for a,b in combinations(I,2)])
cl = I + (0,2)
covs = extend(base, cl, (1,)*9 + (-1,1))
audit("Ringel with 9 antiparallel to 0 and 10 parallel to 2", covs, cl, 3, 0)
```
