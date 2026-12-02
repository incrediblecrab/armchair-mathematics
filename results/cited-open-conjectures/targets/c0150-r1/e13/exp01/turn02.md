```python
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations
from math import gcd, lcm
import sympy as sp

q = sp.symbols("q")
def poly(x):
    return sp.Poly(x, q, domain=sp.ZZ)
one, zero, Q = poly(1), poly(0), poly(q)

@cache
def D(k):
    return one if not k else D(k-1)*(one-Q**k)

@cache
def ga(n, i):
    return one if i in (0, n) else ga(n-1, i-1) + Q**i*ga(n-1, i)

def mul(A, B):
    C = [zero]*(len(A)+len(B)-1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            C[i+j] += ga(i+j, i)*a*b
    return C

sizes, ch, R = [], [], []
def forests(m, lo=0):
    if not m:
        yield ()
    else:
        for i in range(lo, len(sizes)):
            if sizes[i] > m:
                break
            for tail in forests(m-sizes[i], i):
                yield (i,)+tail

for s in range(1, 7):
    for c in list(forests(s-1)):
        A = [one]
        for u in c:
            A = mul(A, R[u])
        R.append(A+[-sum((a*ga(s, i)*D(s-i-1) for i,a in enumerate(A)), zero)])
        sizes.append(s)
        ch.append(c)

def rows(P, h):
    return sp.Matrix([[p.nth(i) for p in P] for i in range(h)])

def integral(row):
    den = lcm(*(int(x.q) for x in row))
    a = tuple(int(den*x) for x in row)
    g = gcd(den, *a)
    return den//g, tuple(v//g for v in a)

def solve_case(k, n, low, P):
    r, budget = n-k, n-1
    f = poly(sp.cyclotomic_poly(r, q))
    M = low.col_join(rows([p.rem(f) for p in P], int(f.degree())))
    echelon, piv = M.rref()
    free = [j for j in range(len(sizes)) if j not in piv]
    W = sp.eye(len(sizes))[:, free]
    den, numer = [], []
    for i, u in enumerate(piv):
        row = [-echelon[i,j] for j in free]
        W[u,:] = sp.Matrix([row])
        a,b = integral(row)
        den.append(a)
        numer.append(b)
    assert M*W == sp.zeros(M.rows, len(free))

    # These tags distinguish a genuine first discrepancy from an
    # identically zero kth log difference on the residue kernel.
    J = rows(P, 1+k*(k-1)//2)*W
    tag_rows = J.T.rref()[1]
    tags = []
    for j in tag_rows:
        _, a = integral(J.row(j))
        g = gcd(*a)
        tags.append(tuple(v//g for v in a))

    gens = list(zip(*(numer+tags)))
    npiv = len(piv)
    groups = defaultdict(lambda: defaultdict(list))
    def visit(lo, left, code, mask, vec):
        key = tuple(v % b for v,b in zip(vec, den))
        tag = vec[npiv:]
        groups[key][tag].append((code, mask, budget-left, vec[:npiv]))
        for i in range(lo, len(free)):
            u = free[i]
            if sizes[u] > left:
                break
            visit(i, left-sizes[u], code+(u,), mask | (1 << u),
                  tuple(a+b for a,b in zip(vec, gens[i])))
    visit(0, budget, (), 0, (0,)*(npiv+len(tags)))

    cross = 0
    for d in groups.values():
        counts = [len(v) for v in d.values()]
        cross += (sum(counts)**2-sum(x*x for x in counts))//2
    print("order", n, "free IDs", free, "discrepancy dimension", len(tags),
          "free-side multisets", sum(len(a) for d in groups.values() for a in d.values()),
          "congruence classes", len(groups), "cross-tag pairs", cross, flush=True)
    if cross > 3_000_000:
        print("Deferred bounded enumeration at", n, flush=True)
        return
    feasible = Counter()
    examples = []
    for d in groups.values():
        for lefts, rights in combinations(d.values(), 2):
            for a, amask, ma, va in lefts:
                for b, bmask, mb, vb in rights:
                    if amask & bmask:
                        continue
                    dp = [(x-y)//h for x,y,h in zip(va,vb,den)]
                    mass = ma + sum(sizes[u]*z for u,z in zip(piv,dp) if z>0)
                    if mass > budget:
                        continue
                    assert mass == mb - sum(sizes[u]*z for u,z in zip(piv,dp) if z<0)
                    feasible[mass] += 1
                    if len(examples) < 5:
                        A = list(a)
                        B = list(b)
                        for u,z in zip(piv,dp):
                            (A if z>0 else B).extend([u]*abs(z))
                        examples.append((sorted(A), sorted(B), budget-mass))
    print("order", n, "feasible unordered differences by one-side mass", dict(sorted(feasible.items())),
          "examples (positive IDs, negative IDs, common mass)", examples, flush=True)

low = sp.Matrix([sizes])
H = [[zero] for _ in sizes]
for k in range(1, 8):
    for u,s in enumerate(sizes):
        h = R[u][k].mul_ground(k) if k <= s else zero
        for i in range(1, min(s,k-1)+1):
            h -= ga(k,i)*R[u][i]*H[u][k-i]
        H[u].append(h)
    P = [h[k] for h in H]
    for n in {6:[24], 7:[25,27,31,37]}.get(k, []):
        solve_case(k, n, low, P)
    low = low.col_join(rows(P, 1+k*(k-1)//2))
```
