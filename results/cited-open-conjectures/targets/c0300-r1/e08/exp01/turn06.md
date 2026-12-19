```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, lcm
import sympy as sp

# Produce a small, solver-independent certificate for the entire port-law slice.
seams = [(i, j, 1 << ((i ^ j) - 1)) for i, j in combinations(range(4), 2)]
Q = [q for q in product(range(8), repeat=4)
     if all(not (q[i] & q[j] & b) for i, j, b in seams)]
rep = {}
for q in Q:
    rep.setdefault(tuple(q.count(m) for m in range(8)), q)
assert len(Q) == 729 and len(rep) == 89
assert max(q.count(7) for q in Q) == 1

# x=(mass[3],mass[5],mass[6],mass[7]). Rows evaluate the eight
# probabilities and 1/4-mass[7]; each must be nonnegative.
p = sp.Rational(3, 8)
rows = sp.Matrix([
    [ 1, 1, 1, 2, -sp.Rational(1,8)],
    [-1,-1, 0,-1, p],
    [-1, 0,-1,-1, p],
    [ 1, 0, 0, 0, 0],
    [ 0,-1,-1,-1, p],
    [ 0, 1, 0, 0, 0],
    [ 0, 0, 1, 0, 0],
    [ 0, 0, 0, 1, 0],
    [ 0, 0, 0,-1, sp.Rational(1,4)],
])
vertices = set()
for ids in combinations(range(9), 4):
    T = rows[list(ids), :]
    if T[:, :4].det() == 0:
        continue
    v = T[:, :4].inv() * (-T[:, 4])
    vals = rows * v.col_join(sp.ones(1, 1))
    if min(vals) >= 0:
        vertices.add(tuple(F(z) for z in vals[:8]))

def perm_law(law, pi):
    out = [F(0)] * 8
    for m in range(8):
        new = sum(((m >> j) & 1) << pi[j] for j in range(3))
        out[new] = law[m]
    return tuple(out)

perms = list(permutations(range(3)))
def signature(law):
    return tuple(law[m] for m in (3,5,6,7))
def representative(law):
    return max((perm_law(law, pi) for pi in perms), key=signature)

orbits = sorted({representative(law) for law in vertices}, key=signature)
assert len(vertices) == 13 and len(orbits) == 7

def pack(law):
    D = lcm(*(z.denominator for z in law))
    unit = D // gcd(D, 4)
    for k in range(unit, 16 * unit + 1, unit):
        target = tuple(int(4*k*z) for z in law)
        opts = sorted((h for h in rep if all(a <= b for a,b in zip(h,target))),
                      key=lambda h: rep[h])
        @lru_cache(None)
        def search(rem, start):
            if not any(rem):
                return ()
            for j in range(start, len(opts)):
                h = opts[j]
                if all(a <= b for a,b in zip(h,rem)):
                    tail = search(tuple(b-a for a,b in zip(h,rem)), j)
                    if tail is not None:
                        return (rep[h],) + tail
            return None
        answer = search(target, 0)
        if answer is not None:
            assert len(answer) == k and all(q in Q for q in answer)
            assert all(sum(q.count(m) for q in answer) == 4*k*law[m] for m in range(8))
            return answer
    raise AssertionError(("no small packing",law))

print("13 vertices; 7 orbits. Each line: (mass[3],mass[5],mass[6],mass[7]); "
      "equal-weight compatible quadruples, followed implicitly by uniform XOR translation.")
for law in orbits:
    cert = pack(law)
    print(tuple(map(str, signature(law))), ":", *("".join(map(str,q)) for q in cert))
    for pi in perms:
        # Relabeling the three edge colors also permutes the nonzero copy indices.
        f = [0] + [j+1 for j in pi]
        assert all(f[i^j] == f[i]^f[j] for i,j in combinations(range(4),2))
        transformed = []
        for q in cert:
            qq = [0]*4
            for i,m in enumerate(q):
                qq[f[i]] = sum(((m>>j)&1)<<pi[j] for j in range(3))
            assert tuple(qq) in Q
            transformed.append(qq)
        target = perm_law(law,pi)
        assert target in vertices
        assert all(sum(q.count(m) for q in transformed) == 4*len(cert)*target[m]
                   for m in range(8))

# Smaller obstruction: add path A-X-Y-B between ANY two cofacial ports.
# In each independent set, the "both endpoints" indicator and both internal
# indicators sum to at most one. Check the bound and attainability exactly.
pathsets = [s for s in range(16) if not (s & (s << 1))]
def both(s):
    return int((s & 9) == 9)
assert max(both(s) + ((s>>1)&1) + ((s>>2)&1) for s in pathsets) == 1
# Exact masses on independent sets of A-X-Y-B attaining all four marginals.
law4 = {9: F(1,4), 5: F(1,8), 10: F(1,8), 2: F(1,4), 4: F(1,4)}
assert set(law4) <= set(pathsets) and sum(law4.values()) == 1
assert all(sum(z for s,z in law4.items() if s>>v&1) == F(3,8) for v in range(4))
assert sum(z*both(s) for s,z in law4.items()) == F(1,4)
print("Sharp upper bound on P(A and B) from this path: 1/4. "
      "A feasible law on any one path-augmented patch therefore certifies "
      "the whole K4 gluing, after thinning and histogram coupling.")
```
