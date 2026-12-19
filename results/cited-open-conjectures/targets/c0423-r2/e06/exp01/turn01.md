```python
from itertools import product, combinations
from math import isqrt
import numpy as np

primes = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
axes = [(1, y, z) for y, z in product((1, -1), repeat=2)]
axis_id = {tuple(x % 5 for x in b): i for i, b in enumerate(axes)}
control = np.array([3, 3, 2], dtype=np.int64)

def project(v, p):
    s = pow(next(int(x) % p for x in v if int(x) % p), -1, p)
    return tuple(int(x) * s % p for x in v)

def quats(N):
    for a in range(isqrt(N) + 1):
        for b in range(-isqrt(N-a*a), isqrt(N-a*a)+1):
            rem = N-a*a-b*b
            for c in range(-isqrt(rem), isqrt(rem)+1):
                d = isqrt(rem-c*c)
                if d*d != rem-c*c:
                    continue
                for e in ((-d, d) if d else (0,)):
                    u = (a, b, c, e)
                    if next(x for x in u if x) > 0:
                        yield u

def matrix(u):
    a,b,c,d = u
    return np.array([
        [a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)],
        [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
        [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]
    ], dtype=np.int64)

def row_orbit(M):
    rows = []
    for row in M:
        r = tuple(map(int, row))
        rows.append(r if next(x for x in r if x) > 0 else tuple(-x for x in r))
    return tuple(sorted(rows))

def prime_data(p):
    # One integer quaternion per left-unit class, with the exceptional parity first.
    U = sorted(u for u in quats(p) if u[1] % 2 == u[2] % 2 == u[3] % 2)
    M = np.array([matrix(u) for u in U])
    assert len(M) == p+1
    assert np.all(M.transpose(0,2,1) @ M == p*p*np.eye(3, dtype=np.int64))
    # Verify coverage of ALL norm-p Hurwitz rotations up to signed output permutation.
    orbits = {row_orbit(m) for m in M}
    assert len(orbits) == p+1
    for u2 in quats(4*p):
        m4 = matrix(u2)
        assert np.all(m4 % 4 == 0) and row_orbit(m4//4) in orbits

    normals = []
    for m in M:
        nz = {project(row, p) for row in m if np.any(row % p)}
        assert len(nz) == 1
        normals.append(nz.pop())
    assert len(set(normals)) == p+1

    pts = [(1,y,z) for y,z in product(range(p), repeat=2)]
    pts += [(0,1,z) for z in range(p)] + [(0,0,1)]
    D = np.array([v for v in pts if pow(-sum(x*x for x in v), (p-1)//2, p) == 1])
    incidence = (D @ np.array(normals).T) % p == 0
    assert len(D) == p*(p+1)//2 and np.all(incidence.sum(axis=1) == 2)
    steps = np.nonzero(incidence)[1].reshape(-1, 2)

    # Index projective directions without needing to invert a coordinate at each step.
    lookup = np.full((p,p,p), -1, dtype=np.int64)
    for s in range(1,p):
        lookup[tuple((s*D % p).T)] = np.arange(len(D))

    image = np.full((4, len(M)), 4, dtype=np.int64)  # 4 = zero coordinate
    for b, axis in enumerate(axes):
        for i, v in enumerate((M @ np.array(axis)) % 5):
            if np.all(v):
                image[b,i] = axis_id[project(v, 5)]
    safe = np.zeros((5, len(D)), dtype=bool)
    for b in range(4):
        safe[b] = np.all(image[b,steps] != 4, axis=1)
    return U, M, D, steps, lookup, image, safe

data = {p: prime_data(p) for p in primes}
cb = axis_id[project(control, 5)]
assert control @ control == 22

def scan(p, q):
    _, M, Dp, steps, lp, image, gp = data[p]
    _, _, Dq, _, lq, _, gq = data[q]
    # The denominator p is a unit mod q and mod 5, so it drops out projectively.
    transported = np.array([lq[tuple(((Dq @ m.T) % q).T)] for m in M])
    assert np.all(transported >= 0)
    cp, cq = int(lp[tuple(control % p)]), int(lq[tuple(control % q)])
    eligible = all(pow(-22, (r-1)//2, r) == 1 for r in (p,q))
    assert eligible == (cp >= 0 and cq >= 0)
    counts, witness = [], None
    for b in range(4):
        pi = np.flatnonzero(gp[b])
        qi = np.flatnonzero(gq[b])
        # ok[i,j] tests BOTH integral q-steps after p-step i at original q-direction j.
        ok = gq[image[b,:,None], transported]
        branch0 = ok[np.ix_(steps[pi,0], qi)]
        both = branch0 & ok[np.ix_(steps[pi,1], qi)]
        counts.append((len(Dp)*len(Dq), len(pi)*len(Dq), len(pi)*len(qi),
                       int(branch0.sum()), int(both.sum())))
        if eligible and b == cb:
            assert gp[b,cp] and gq[b,cq] and np.all(ok[steps[cp],cq])
        if witness is None and both.any():
            i,j = np.argwhere(both)[0]
            witness = (axes[b], Dp[pi[i]].tolist(), Dq[qi[j]].tolist())
    return tuple(map(int, np.sum(counts, axis=0))), counts, eligible, witness

results = {(p,q): scan(p,q) for p in primes for q in primes if p != q}
print("Final survivors (p<q), columns are the primes larger than p in ascending order:")
for p in primes[:-1]:
    print(p, [results[p,q][0][-1] for q in primes if q > p])
print("Reverse-order discrepancies in final counts:",
      [(p,q,results[q,p][0][-1]) for p,q in combinations(primes,2)
       if results[p,q][0][-1] != results[q,p][0][-1]])
wins = [k for k,r in results.items() if not r[0][-1]]
controls = [k for k,r in results.items() if k[0] < k[1] and r[2]]
print("Control 22 passed in both orders for:", controls)
print("Zero pairs (ascending orientation):", [k for k in wins if k[0] < k[1]])
key = min(wins) if wins else min(combinations(primes,2), key=lambda k: results[k][0][-1])
r = results[key]
print("Detailed pair:", key, "stages: initial, p-safe, p-and-q-safe, first branch safe, both branches safe")
print("Totals:", r[0], "by axis:", list(zip(axes,r[1])), "first survivor:", r[3])
if wins:
    for p in key:
        print("Denominator", p, ": quaternion and rotation numerator, in branch-index order")
        for u,m in zip(*data[p][:2]):
            print(u, m.tolist())
```
