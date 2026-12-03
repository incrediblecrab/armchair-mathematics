```python
from collections import Counter
from itertools import combinations
import sympy as sp

V = range(16)
E = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(E)}

def action(a, b):
    return [idx[tuple(sorted(((a*u+b) % 16, (a*v+b) % 16)))] for u, v in E]

R = [action(1, t) for t in V]
S = [action(-1, t) for t in V]

def image(mask, perm):
    out = 0
    while mask:
        bit = mask & -mask
        out |= 1 << perm[bit.bit_length()-1]
        mask ^= bit
    return out

# A biplane incidence matrix is invertible and intertwines the two
# permutation actions, so these point fixed counts also hold for blocks.
orbits = {}
for k in (1, 2, 4, 8, 16):
    fixed = 1 + sum(i == j for i, j in enumerate(R[k % 16]))
    rem = fixed - sum(n*c for n, c in orbits.items() if k % n == 0)
    assert rem % k == 0
    orbits[k] = rem // k
print("rotation orbit counts (all points, hence all blocks):", orbits)
print("reflection fixed points:", [1 + sum(i == j for i, j in enumerate(S[t])) for t in (0, 1)])

# Enumerate the required length-8 orbit locally. Its two diameters must
# be opposite on Z8: overlap in one diameter with a translate would give
# odd intersection size, since all other edges come in half-turn pairs.
# Translate the diameter indices to {0,4}; a stabilizing reflection then
# has parameter 0 or 4 mod 8, and translation by 8 already fixes the seed.
diam = (1 << idx[0, 8]) | (1 << idx[4, 12])
short = set()

for t in (0, 4):
    edge_orbits = {
        tuple(sorted({i, R[8][i], S[t][i], R[8][S[t][i]]}))
        for i, (u, v) in enumerate(E) if v-u != 8
    }
    groups = [[] for _ in range(8)]
    for orb in edge_orbits:
        deg = Counter(w for i in orb for w in E[i] if w < 8)
        groups[min(deg)].append((sum(1 << i for i in orb), deg))
    choices = [[[] for _ in range(3)] for _ in range(8)]
    for v, group in enumerate(groups):
        for size in (0, 1, 2):
            for subset in combinations(group, size):
                deg = Counter()
                mask = 0
                for m, ds in subset:
                    deg.update(ds)
                    mask |= m
                if all(n <= 2 for n in deg.values()):
                    choices[v][deg[v]].append((mask, tuple(deg.items())))

    def visit(v, mask, left):
        if v == 8:
            assert mask.bit_count() == 16 and not any(left)
            orbit = [image(mask, R[j]) for j in range(8)]
            if all((mask & m).bit_count() == 2 for m in orbit[1:]):
                short.add(tuple(sorted(orbit)))
            return
        for m, ds in choices[v][left[v]]:
            if all(left[w] >= n for w, n in ds):
                nxt = left.copy()
                for w, n in ds:
                    nxt[w] -= n
                visit(v+1, mask | m, nxt)

    visit(0, diam, [2-int(w in (0, 4)) for w in range(8)])

pencil = [(1 << 120) | sum(1 << i for i, e in enumerate(E) if v in e) for v in V]

def signable(rows):
    basis = {}
    for a, row in enumerate(rows):
        for b in range(a):
            shared = row & rows[b]
            assert shared.bit_count() == 2
            eq = 1 | (shared << (1+121*a)) | (shared << (1+121*b))
            while eq > 1:
                p = eq.bit_length()-1
                if p not in basis:
                    basis[p] = eq
                    break
                eq ^= basis[p]
            if eq == 1:
                return False
    return True

print("internally compatible length-8 orbits:", len(short))
for d in (1, 2, 4):
    fixed = sum(1 << i for i, (u, v) in enumerate(E) if min(v-u, 16-v+u) == d)
    eligible = [o for o in short if (o[0] & fixed).bit_count() == 2]
    print("fixed step, compatible short orbits, signable with pencil and fixed factor:",
          d, len(eligible), sum(signable([*pencil, fixed, *o]) for o in eligible))

# Test a necessary condition on ALL assemblies, even unsigned ones.
# On the rotation-by-8 anti-invariant lattice, each length-16 orbit
# contributes one free generator over T=Z[x]/(x^8+1), and shorter orbits
# contribute nothing. A generator and its first seven shifts are mutually
# orthogonal differences of point (or block) basis vectors, of norm^2 2.
# Thus the incidence map is a square M over T with M bar(M)^t = 14 I,
# where bar(x)=x^-1. A reflection on either lattice is bar followed by
# a monomial matrix with entries signed powers of x. Intertwining gives
# bar(det M) = unit * det M, with unit a power of x (since x^8=-1).
# Consequently (det M)^2 = 14^rank * x^j for some j mod 16.
rank = orbits[16]
x = sp.symbols("x")
f = sp.Poly(x**8 + 1, x, modulus=7)
fac = f.factor_list()[1]
print("primitive-component rank:", rank)
print("x^8+1 factors mod 7:", [(str(h.as_expr()), e) for h, e in fac])
print("gcd with derivative mod 7:", f.gcd(f.diff()).as_expr())
assert all(e == 1 for _, e in fac)

# T/7T is reduced by the squarefree factorization. Hence if 7 divides
# every coefficient of a square, it divides every coefficient of its root.
# Removing the common 7-content first shows that a nonzero square has
# EVEN minimum coefficient valuation. Check the RHS for every phase.
def v7(n):
    n = abs(int(n))
    assert n
    v = 0
    while n % 7 == 0:
        n //= 7
        v += 1
    return v

F = sp.Poly(x**8 + 1, x, domain=sp.ZZ)
vals = []
for j in range(16):
    rhs = sp.Poly(14**rank * x**j, x, domain=sp.ZZ).rem(F)
    vals.append(min(v7(c) for c in rhs.coeffs()))
print("required square: scalar =", 14**rank, "; coefficient valuations by phase:", vals)
print("phases surviving square test:", [j for j, v in enumerate(vals) if v % 2 == 0])
```
