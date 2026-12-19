```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb, factorial, gcd, prod
import numpy as np
import sympy as sp

n = 8
fac = factorial(n)

def partitions(m, cap):
    if m == 0:
        yield ()
    for a in range(min(m, cap), 0, -1):
        for tail in partitions(m-a, a):
            yield (a,) + tail

L = list(partitions(n, n))
N = len(L)
assert N == 22

@cache
def assign(rho, caps):
    # Coefficient of x^caps in p_rho: assign its labeled factors to variables.
    if not rho:
        return int(not any(caps))
    r = rho[0]
    return sum(assign(rho[1:], caps[:i] + (a-r,) + caps[i+1:])
               for i, a in enumerate(caps) if a >= r)

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    r = rho[0]
    beads = [a + len(lam)-1-i for i, a in enumerate(lam)]
    total = 0
    for b in beads:
        c = b-r
        if c < 0 or c in beads:
            continue
        moved = sorted([d for d in beads if d != b] + [c], reverse=True)
        nu = tuple(d-len(lam)+1+i for i, d in enumerate(moved)
                   if d-len(lam)+1+i > 0)
        total += (-1)**sum(c < d < b for d in beads) * chi(nu, rho[1:])
    return total

z = [prod(r**m * factorial(m) for r, m in Counter(rho).items()) for rho in L]
C = sp.Matrix([[chi(lam, rho) for rho in L] for lam in L])
assert C.T * C == sp.diag(*z)
B = sp.Matrix([[assign(rho, alpha) for rho in L] for alpha in L])
T = sp.diag(*z) * B.inv()
assert all(x.is_Integer for x in T)

def int_array(matrix):
    return np.array([[int(v) for v in row] for row in matrix.tolist()], dtype=object)

T, C = int_array(T), int_array(C)
perms = np.array(list(permutations(range(n))), dtype=np.uint8)

def numerator(mu):
    cells = [(r, c) for r in reversed(range(len(mu))) for c in range(mu[r])]
    index = {cell: i for i, cell in enumerate(cells)}
    triples, descents = [], []
    for i, (r, c) in enumerate(cells):
        w = index.get((r-1, c))
        triples.extend((i, index[r, d], w) for d in range(c+1, mu[r]))
        if w is not None:
            leg = sum(a > c for a in mu[r+1:])
            descents.append((i, w, leg+1))
    A = len(triples)
    M = sum(r*a for r, a in enumerate(mu))
    U = M+n
    assert A == sum(comb(a, 2) for a in mu)
    assert M == sum(weight for _, _, weight in descents)
    H = np.zeros((N, A+1, M+1), dtype=object)
    for k, alpha in enumerate(L):
        labels = np.repeat(np.arange(len(alpha), dtype=np.uint8), alpha)
        f = labels[perms]
        inv = np.zeros(fac, dtype=np.int16)
        maj = np.zeros_like(inv)
        for i, j, w in triples:
            parity = f[:, i] > f[:, j]
            if w is not None:
                parity ^= (f[:, i] > f[:, w]) ^ (f[:, j] > f[:, w])
            inv += parity
        for i, w, weight in descents:
            maj += weight * (f[:, i] > f[:, w])
        counts = np.bincount(inv*(M+1)+maj, minlength=(A+1)*(M+1))
        repetitions = prod(factorial(a) for a in alpha)
        assert np.all(counts % repetitions == 0)
        H[k] = (counts // repetitions).reshape(A+1, M+1)

    # Z[rho] = z_rho [p_rho] H. Each plethystic factor is u^r - 1.
    Z = (T @ H.reshape(N, -1)).reshape(H.shape)
    G = np.zeros((N, A+1, U+1), dtype=object)
    for k, rho in enumerate(L):
        mult = {0: 1}
        for r in rho:
            new = defaultdict(int)
            for j, b in mult.items():
                new[j+r] += b
                new[j] -= b
            mult = new
        block = ((fac//z[k])*C[:, k])[:, None, None] * Z[k][None, :, :]
        for j, b in mult.items():
            G[:, :, j:j+M+1] += b*block
    assert np.all(G % fac == 0)
    G //= fac

    # Independent triangularity check: [s_mu]G = prod_c(u^(leg+1)-q^arm).
    lead = {(0, 0): 1}
    for r, c in cells:
        arm, leg = mu[r]-c-1, sum(a > c for a in mu[r+1:])
        new = defaultdict(int)
        for (i, j), b in lead.items():
            new[i, j+leg+1] += b
            new[i+arm, j] -= b
        lead = new
    assert all(G[L.index(mu), i, j] == lead.get((i, j), 0)
               for i in range(A+1) for j in range(U+1))
    return A, U, G

X = sp.Symbol("x")

@cache
def positive_root_boxes(coeff):
    # Ascending coefficients. Drop roots at x=0; the domain is x=h-A>0.
    while coeff[0] == 0:
        coeff = coeff[1:]
    if all(a >= 0 for a in coeff) or all(a <= 0 for a in coeff):
        return ()
    P = sp.Poly.from_list(list(reversed(coeff)), X, domain=sp.ZZ)
    return tuple(box for box, multiplicity in
                 P.intervals(inf=0, eps=sp.Rational(1, 4)))

# Basis for 7! P(A+x) from forward differences starting at x=1.
basis = []
falling = [1]
for r in range(n):
    basis.append([a*(factorial(n-1)//factorial(r)) for a in falling])
    new = [0]*(len(falling)+1)
    for i, a in enumerate(falling):
        new[i] -= (r+1)*a
        new[i+1] += a
    falling = new

def search(mu):
    A, U, G = numerator(mu)
    tab = []
    for x in range(1, n+2):
        h = A+x
        arr = np.zeros((N, h*U+A+1), dtype=object)
        for j in range(U+1):
            arr[:, h*j:h*j+A+1] += G[:, :, j]
        for _ in range(n):
            arr = np.cumsum(arr, axis=1)
        arr *= (-1)**n
        assert np.all(arr[:, -n:] == 0)
        tab.append(arr)

    stats, degrees = Counter(), Counter()
    example = None
    first_negative = None
    for k, lam in enumerate(L):
        support = [(i, j, int(G[k,i,j])) for i in range(A+1)
                   for j in range(U+1) if G[k,i,j]]
        if not support:
            stats["identically_zero_targets"] += 1
            continue
        umax = max(j for i, j, b in support)
        degrees[umax] += 1
        for v in range(1, umax+1):
            for s in range(A+1):
                stats["boundary_polynomials"] += 1
                values = [int(arr[k,(A+x)*v+s]) for x, arr in enumerate(tab, 1)]
                row = values[:n]
                dif = []
                while row:
                    dif.append(row[0])
                    row = [b-a for a, b in zip(row, row[1:])]
                assert sum(a*comb(n, r) for r, a in enumerate(dif)) == values[n]
                if lam == (3,2,2,1) and v == 2 and s == 0:
                    example = (lam, v, s, dif)
                if not any(dif):
                    stats["identically_zero_boundaries"] += 1
                    continue
                if min(dif) >= 0:
                    stats["nonzero_with_nonnegative_Newton_certificate"] += 1
                p = [sum(dif[r]*basis[r][i] for r in range(i,n)) for i in range(n)]
                while not p[-1]:
                    p.pop()
                content = gcd(*p)
                boxes = positive_root_boxes(tuple(a//content for a in p))
                if boxes:
                    stats["boundaries_with_positive_real_roots"] += 1
                # Every open sign interval containing a positive integer has
                # a least such integer: 1 or floor(its left root)+1.
                points = {1}
                for left, right in boxes:
                    assert right-left <= sp.Rational(1,4)
                    points.update([int(sp.floor(left))+1, int(sp.floor(right))+1])
                for x in sorted(points):
                    val = sum(a*x**i for i, a in enumerate(p))
                    if val >= 0:
                        continue
                    h = A+x
                    d = h*v+s
                    direct = (-1)**n * sum(b*comb(d-i-h*j+n-1, n-1)
                                           for i,j,b in support if d >= i+h*j)
                    assert val == factorial(n-1)*direct
                    stats["boundaries_negative_at_an_integer"] += 1
                    if first_negative is None:
                        first_negative = dict(mu=mu, lam=lam, h=h, k=-h, d=d,
                                              v=v, s=s, coefficient=direct, G=support)
                    break
    print("mu", mu, "A", A, "shift exponent / h", U, flush=True)
    print("deg_u : number of nonzero targets", dict(sorted(degrees.items())))
    print("counts", dict(stats))
    print("example (lambda,v,s, forward differences at h=A+1)", example)
    print("first negative certificate", first_negative, flush=True)

for mu in [(4,3,1), (3,3,2)]:
    search(mu)
```
