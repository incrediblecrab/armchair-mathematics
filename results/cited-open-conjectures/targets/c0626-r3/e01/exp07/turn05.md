```python
from itertools import product, permutations, combinations, islice
from collections import Counter
import math
import time
import numpy as np

start = time.monotonic()

def vec(m, k):
    return np.array(list(product(range(m), repeat=k)), dtype=np.int16)

def radix(m, k):
    return m**np.arange(k-1, -1, -1, dtype=np.int64)

def base_orbits(b, k, p):
    V = vec(b, k)
    W = vec(p, k)
    R = (-V @ V.T) % b
    K = (V @ W[1:].T) % p
    perms = list(permutations(range(k)))
    tabs = [V[:, perm] @ radix(b, k) for perm in perms]
    sy = V.sum(1)
    fact = math.factorial(k)
    reps = {}
    it = combinations(range(1, len(V)), k)
    while batch := list(islice(it, 4096)):
        J = np.array(batch, dtype=np.int16)
        ok = ~np.any(np.bitwise_or.reduce([K[J[:, i]] for i in range(k)]) == 0, axis=1)
        J = J[ok]
        L = sy + sum(R[J[:, i]] for i in range(k))
        J = J[~np.any((L == b) | (L == k*b), axis=1)]
        for row in J:
            key = tuple(row)
            if key not in reps:
                orb = {tuple(sorted(t[row].tolist())) for t in tabs}
                leader = min(orb)
                for other in orb:
                    reps[other] = (leader == other, len(orb)*fact)
    return [(V[list(key)], m) for key, (keep, m) in reps.items() if keep]

# For q=p*b write A=A0+b*L. Fix z=(y+beta*1) mod b, so
# y=(z-beta mod b)+b*v. The entire dependence on the unknown lift
# is the single vector L*(z mod p). Tabulate every possible value.
class Lift:
    def __init__(self, b, k, p):
        self.b, self.k, self.p = b, k, p
        self.V, self.Z = V, Z = vec(p, k), vec(b, k)
        self.rad = rad = radix(p, k)
        self.N = len(V)
        self.zid = (Z % p) @ rad
        self.dot = (V @ V.T) % p
        self.add = (((V[:, None] + V) % p) @ rad).astype(np.int16)
        self.mul = np.array([((i*V) % p) @ rad for i in range(p)], dtype=np.int16)
        self.dirs = [i for i in range(1, len(V)) if next(t for t in V[i] if t) == 1]

    def tables(self, A):
        V, Z, p, k, b = self.V, self.Z, self.p, self.k, self.b
        N, rad = len(V), self.rad
        q = p*b
        hi = V.sum(1) + ((V[:, None] - V @ A.T) % p).sum(2)
        mx = 2*k*(p-1)
        reach = np.zeros((mx+1, N), dtype=bool)
        reach[hi, np.arange(N)[:, None]] = True
        proj = np.ones((N, N), dtype=bool)
        actual = np.ones((p, N, N), dtype=bool)
        for beta, alpha in product(range(2), repeat=2):
            lo = (Z-beta) % b
            t = (lo+beta-Z)//b
            neg = -alpha-Z @ A.T
            xlo = neg % b
            carry = (neg-xlo)//b - t @ A.T
            idx = (((carry[:, None]-V) % p) @ rad).astype(np.int16)
            base = lo.sum(1) + xlo.sum(1)

            def allowed(offset):
                length = base + offset
                hit = np.zeros(idx.shape, dtype=bool)
                for target in (q, k*q):
                    h = (target-length)//b
                    valid = (target-length == h*b) & (h >= 0) & (h <= mx)
                    hit |= valid[:, None] & reach[h.clip(0, mx)[:, None], idx]
                return ~hit

            # For larger exponents scale only long basis terms.
            if not (alpha or beta):
                np.logical_and.at(proj, self.zid, allowed(0))
            # Choose y_short=-beta mod p; the short-input column drops
            # out. The short output from the long inputs is sc=brow*z.
            for sc in range(p):
                offset = alpha+beta+(-beta)%p+(-alpha-sc)%p
                np.logical_and.at(actual[sc], self.zid, allowed(offset))
        return proj, actual

    def solve(self, H):
        # Count linear maps L satisfying Lz in H[z] on every direction.
        # Return an upper bound explicitly marked inexact if a resource
        # cap is reached, never a success inferred from truncation.
        V, N, p, k = self.V, self.N, self.p, self.k
        if not H[0, 0]:
            return 0, True, None
        H = H.copy()
        for z in self.dirs:
            for t in range(2, p):
                H[z] &= H[self.mul[t, z], self.mul[t]]
        weights = H.sum(1)
        if any(weights[z] == 0 for z in self.dirs):
            return 0, True, None
        span = np.array([0], dtype=np.int16)
        vals = np.zeros((1, 1), dtype=np.int16)
        axes = []
        sample = None

        def recover(points, images):
            if not points:
                return np.zeros((k, k), dtype=np.int16)
            prods = self.dot[:, points]
            return np.stack([V[np.flatnonzero(np.all(prods == col, axis=1))[0]]
                             for col in V[images].T])

        while True:
            pending = set(z for z in self.dirs if weights[z] < N) - set(span.tolist())
            if not pending:
                if sample is None:
                    sample = recover(axes, [vals[0, np.flatnonzero(span == z)[0]] for z in axes])
                return len(vals)*N**(k-len(axes)), True, sample
            z = min(pending, key=lambda a: (weights[a], a))
            extended = np.concatenate([self.add[span, self.mul[t,z]] for t in range(p)])
            last = not (pending - set(extended.tolist()))
            checks = sorted((int(weights[a]), t, j, int(a))
                            for t in range(1, p) for j in range(len(span))
                            if (a := extended[t*len(span)+j]) in pending and a != z)
            if len(vals)*int(weights[z]) > 2000000:
                return len(vals)*N**(k-len(axes)), False, None
            rows = []
            count = 0
            for w in np.flatnonzero(H[z]):
                ok = np.ones(len(vals), dtype=bool)
                for _, t, j, a in checks:
                    ok &= H[a, self.add[vals[:,j], self.mul[t,w]]]
                    if not np.any(ok):
                        break
                n = int(ok.sum())
                if not n:
                    continue
                count += n
                if last:
                    if sample is None:
                        v = vals[np.flatnonzero(ok)[0]]
                        sample = recover(axes+[z], [v[np.flatnonzero(span == a)[0]]
                                                   for a in axes]+[w])
                else:
                    if count*len(extended) > 4000000:
                        return len(vals)*N**(k-len(axes)), False, None
                    rows.append(np.concatenate([self.add[vals[ok], self.mul[t,w]]
                                                for t in range(p)], axis=1))
            if last or not count:
                return count*N**(k-len(axes)-1), True, sample
            span, vals, axes = extended, np.concatenate(rows), axes+[z]

def check_completions(A, row, p, q):
    k = len(A)
    V, Y = vec(p, k), vec(q, k)
    sy = Y.sum(1)
    yr = (Y @ row) % p
    tried = 0
    for col, u in product(V, range(1, p)):
        tried += 1
        found = False
        for alpha, beta, ys in product(range(2), range(2), range(p)):
            X = (-alpha-(Y+beta) @ A.T-(q//p)*col*(ys+beta)) % q
            xs = (-alpha-yr-beta*row.sum()-u*(ys+beta)) % p
            lengths = sy + ys + X.sum(1) + xs + alpha + beta
            if np.any(lengths == k*q):
                found = True
                break
        if not found:
            M = np.zeros((k+1, k+1), dtype=int)
            M[:k,:k], M[k,:k], M[:k,k], M[k,k] = A, row, (q//p)*col, u
            orders = (q,)*k+(p,)
            U = [e for i,e in enumerate(np.eye(k+1, dtype=int))
                 for _ in range(orders[i]-1)] + [np.ones(k+1, dtype=int)]
            S = U + [(M @ e) % orders for e in U]
            dp = np.zeros((k*q+1, *orders), dtype=bool)
            dp[(0,)*(k+2)] = True
            for g in S:
                dp[1:] |= np.roll(dp[:-1], tuple(g), axis=tuple(range(1,k+2)))
            assert not dp[(k*q,)+(0,)*(k+1)]
            print("COUNTEREXAMPLE", orders, "M rows", M.tolist(), "length", len(S),
                  "independent indexed-subset reachability gives N_target=0", flush=True)
            raise SystemExit
    return tried

def run(b, k, p, reps, long_total, get_next=False):
    eng = Lift(b,k,p)
    N = eng.N
    q = p*b
    total = long_total*N**k
    proj_left = act_left = caps_p = caps_a = checks = 0
    nxt = {}
    perms = list(permutations(range(k)))
    if get_next:
        allL = vec(N,k)
        image = ((eng.V[allL] @ eng.V.T) % p).transpose(0,2,1) @ eng.rad
    for A, mass in reps:
        hp, ha = eng.tables(A)
        if get_next:
            survivors = allL[np.all(hp[np.arange(N),image], axis=1)]
            n = len(survivors)
            for L in survivors:
                B = A+b*eng.V[L]
                keys = {tuple(sorted(tuple(r) for r in B[:,perm].tolist())) for perm in perms}
                nxt[min(keys)] = len(keys)*math.factorial(k)
        else:
            n, exact, _ = eng.solve(hp)
            caps_p += not exact
        proj_left += n*mass

        # A direction with an empty domain eliminates this short row
        # simultaneously for all N**k long-block lifts.
        possible = ha.any(axis=2)
        for row in np.flatnonzero(possible[eng.dot, np.arange(N)].all(axis=1)):
            H = ha[eng.dot[row], np.arange(N)]
            n, exact, L = eng.solve(H)
            caps_a += not exact
            act_left += n*mass
            if n and L is not None and checks < 2:
                checks += 1
                print("full completion check", q, (A+b*L).tolist(), eng.V[row].tolist(),
                      "target-positive completions", check_completions(A+b*L, eng.V[row], p,q),
                      flush=True)
    print("q", q, "long blocks", total, "actual (long block,short row) pairs", total*N,
          "not eliminated", act_left, "capped orbit jobs", caps_a,
          "completions per pair", N*(p-1),
          "larger-q projection: not eliminated", proj_left, "capped orbit jobs", caps_p,
          "seconds", round(time.monotonic()-start,1), flush=True)
    if get_next:
        assert sum(nxt.values()) == proj_left
    return [(np.array(A,dtype=np.int16), m) for A,m in nxt.items()], total

tern = base_orbits(3,4,3)
assert len(tern) == 232 and sum(m for _,m in tern) == 110592
run(3,4,3,tern,24261120)
binary = base_orbits(4,3,2)
assert len(binary) == 4 and sum(m for _,m in binary) == 144
binary, total = run(4,3,2,binary,86016,True)
assert sum(m for _,m in binary) == 1152
binary, total = run(8,3,2,binary,total,True)
if time.monotonic()-start < 170 and len(binary) < 400:
    run(16,3,2,binary,total)
```
