```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import itertools
import math
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

deadline = time.monotonic() + 270
rng = np.random.default_rng(625802)
n = 18
U = (1 << n) - 1
domain = np.arange(U + 1, dtype=np.int32)
bit = 1 << np.arange(n, dtype=np.int32)

def mask(v):
    return sum(1 << int(i) for i in np.flatnonzero(v))

def unpack(s):
    return ((int(s) & bit) != 0).astype(np.int64)

def union_table(singletons):
    a = np.empty(U + 1, dtype=np.int32)
    a[0] = 0
    for i, t in enumerate(singletons):
        h = 1 << i
        a[h:2*h] = a[:h] | int(t)
    return a

digits9 = ((np.arange(512)[:, None] >> np.arange(9)) & 1).astype(np.int64)
subs9 = [np.flatnonzero((np.arange(512) & ~i) == 0).astype(np.int32)
         for i in range(512)]

def sums(y):
    lo = digits9 @ y[:9]
    hi = digits9 @ y[9:]
    return (hi[:, None] + lo).ravel()

# Quotient only the parent sets by actual graph automorphisms. For each
# representative, ALL disjoint child sets are tested, without any symmetry
# constraint on the child set or on the eventual vertex weights.
perms = []
rep = domain.copy()
for flip, t in itertools.product(range(2), range(3)):
    p = np.array([6*i + 2*((a + (1-2*b)*t) % 3) + (b ^ flip)
                  for i, a, b in itertools.product(range(3), range(3), range(2))])
    perms.append(p)
    rep = np.minimum(rep, union_table([1 << int(j) for j in p]))
parents, multiplicity = np.unique(rep, return_counts=True)
size = 1 << (n - sums(np.ones(n, dtype=np.int64))[parents])
assert int(size @ multiplicity) == 3**18

def signed(F):
    return 2*F - ((F + F @ F) > 0).astype(np.int64)

A = [[0, 2, 4], [1, 0, 4], [4, 4, 0]]

def seed(edit):
    i0, j0, d0, replace = edit
    F = np.zeros((n, n), dtype=np.int64)
    for i, j, a, b in itertools.product(range(3), range(3), range(3), range(2)):
        u = 6*i + 2*a + b
        for d in range(3):
            if A[i][j] & (1 << d) and not (replace and (i,j,d) == (i0,j0,d0)):
                F[u, 6*j + 2*((a+d) % 3) + b] = 1
        if (i,j) == (i0,j0):
            F[u, 6*j + 2*((-a-d0) % 3) + 1-b] = 1
    assert not np.any(F * F.T)
    for p in perms:
        assert np.array_equal(F[np.ix_(p,p)], F)
    closure = F.astype(bool) | np.eye(n, dtype=bool)
    for _ in range(5):
        closure = closure @ closure
    return F if closure.all() else None

def integer_ray(v, valid):
    for bound in (1000, 1000000, 100000000):
        f = [Fraction(float(t)).limit_denominator(bound) for t in v]
        L = math.lcm(*(t.denominator for t in f))
        a = [int(L*t) for t in f]
        g = math.gcd(*a)
        if not g:
            continue
        a = [t//g for t in a]
        if min(a) < 0 or sum(a) >= 2**55:
            continue
        a = np.array(a, dtype=np.int64)
        if valid(a):
            return a
    raise ArithmeticError("could not reconstruct an exact certificate")

def dual(H, cost=None):
    k = H.shape[0]
    res = linprog(np.zeros(k) if cost is None else cost, A_ub=H.T,
                  b_ub=np.zeros(H.shape[1]), A_eq=np.ones((1,k)),
                  b_eq=[1], bounds=(0,None), method="highs-ds")
    if res.status == 2:
        return None
    assert res.success, res.message
    return integer_ray(res.x, lambda y: np.max(y @ H) <= 0)

def literal(F, p, c):
    G = np.zeros((n+1,n+1), dtype=np.int64)
    G[:n,:n] = F
    G[:n,n] = unpack(p)
    G[n,:n] = unpack(c)
    assert not np.any(G * G.T)
    return G

def search(F, edit):
    M = signed(F)
    R = (F + F @ F > 0)
    pred = union_table([mask(F[:,j]) for j in range(n)])
    succ = union_table([mask(F[i]) for i in range(n)])
    cb = domain | succ
    pb = parents | pred[parents]
    unreach = [mask(~R[:,j]) for j in range(n)]
    live = np.ones(len(parents), dtype=bool)
    oldkeys = set()

    def base_cut(y):
        if np.max(y @ M) > 0:
            return
        for p in perms:
            yp = y[p]
            key = tuple(yp)
            if key in oldkeys:
                continue
            oldkeys.add(key)
            s = sums(yp)
            # The column at the new vertex is +1 on parents, -1
            # on their nonparent predecessors. All old entries only fall.
            live[:] &= 2*s[parents] > s[pb]

    base_cut(np.ones(n, dtype=np.int64))
    for j in range(3):
        base_cut(np.repeat(np.eye(3, dtype=np.int64)[j], 6))

    order = rng.permutation(len(parents))
    misses = tried = 0
    for t in order:
        if not live[t]:
            continue
        if misses >= 240 or tried >= 1800 or time.monotonic() >= deadline:
            break
        tried += 1
        p = int(parents[t])
        b = unpack(p) - unpack(int(pred[p]) & ~p)
        y = dual(M, b)
        if y is not None and int(y @ b) <= 0:
            base_cut(y)
            assert not live[t]
            misses = 0
        else:
            misses += 1

    accounted = int(size[~live] @ multiplicity[~live])
    left = np.flatnonzero(live)
    print("edit", edit, "excluded for every disjoint child set by old duals:",
          accounted, "remaining representative attachments:", int(size[left].sum()),
          flush=True)

    # Given an old dual part y and new coefficient t, write a=yᵀM.
    # A child column j has score a[j]+t-y(P ∩ unreachedPredecessors[j]).
    # A nonchild column has score a[j]-t*[j ∈ succ(C)]. These tests,
    # together with the new column, are necessary AND sufficient for this
    # specific vector to certify this attachment.
    def predicates(ray, pm):
        y, t = ray[:n], int(ray[n])
        a = y @ M
        s = sums(y)
        ok = 2*s[pm] <= s[pm | pred[pm]]
        forbidden = np.zeros(len(pm), dtype=np.int32)
        for j in np.flatnonzero(a+t > 0):
            forbidden |= ((s[pm & unreach[j]] < a[j]+t).astype(np.int32) << int(j))
        return ok, forbidden, mask(a > t), mask(a > 0)

    def test(predicates_, ix, cs):
        ok, forbidden, mandatory, positive = predicates_
        return (ok[ix] & ((cs & forbidden[ix]) == 0) &
                ((cs & mandatory) == mandatory) & ((cb[cs] & positive) == positive))

    for _ in range(32):
        states = rng.integers(3, size=n)
        p, c = mask(states == 1), mask(states == 2)
        H = signed(literal(F,p,c))
        ray = rng.integers(0,5,size=n+1)
        # Compare actual integer column values before testing the compressed
        # certificate, so negative test cases check more than a Boolean result.
        y, t = ray[:n], int(ray[n])
        pv, cv = unpack(p), unpack(c)
        expected = np.r_[y @ M - cv*((y*pv) @ (~R)) +
                         t*(cv-unpack(int(succ[c]) & ~c)),
                         y @ (pv-unpack(int(pred[p]) & ~p))]
        assert np.array_equal(ray @ H, expected)
        assert bool(test(predicates(ray,np.array([p])), 0, c)) == (max(expected) <= 0)

    scores = {}
    chunks = lp_calls = 0
    at = 0
    while at < len(left) and time.monotonic() < deadline:
        end = at + int(np.searchsorted(np.cumsum(size[left[at:]]), 3000000,
                                      side="right"))
        end = max(at+1, end)
        ids = left[at:end]
        pm = parents[ids]
        mu = multiplicity[ids]
        ix = np.repeat(np.arange(len(pm), dtype=np.int32), size[ids])
        cs = np.empty(len(ix), dtype=np.int32)
        off = 0
        for p in pm:
            free = U ^ int(p)
            a, b = subs9[free & 511], subs9[free >> 9]
            c = ((b[:,None] << 9) | a).ravel()
            cs[off:off+len(c)] = c
            off += len(c)
        assert off == len(ix)
        chunk_count = int(size[ids] @ mu)
        used = set()

        def apply(ray):
            nonlocal ix, cs
            key = tuple(map(int,ray))
            if key in used or not len(ix):
                return 0
            used.add(key)
            eliminate = test(predicates(ray,pm), ix, cs)
            removed = int(np.count_nonzero(eliminate))
            if removed:
                scores[key] = scores.get(key,0) + removed
                keep = ~eliminate
                ix, cs = ix[keep], cs[keep]
            return removed

        apply(np.r_[np.zeros(n,dtype=np.int64),1])
        for key in sorted(scores, key=scores.get, reverse=True)[:512]:
            if time.monotonic() >= deadline or not len(ix):
                break
            apply(np.array(key,dtype=np.int64))

        while len(ix) and time.monotonic() < deadline:
            k = int(rng.integers(len(ix)))
            p, c = int(pm[ix[k]]), int(cs[k])
            G = literal(F,p,c)
            H = signed(G)
            # First try a dual that does not need any old-to-old losses.
            # Failure on this upper bound never eliminates an attachment.
            upper = H.copy()
            upper[:n,:n] = M
            y = dual(upper)
            lp_calls += 1
            if y is None:
                y = dual(H)
                lp_calls += 1
            if y is None:
                res = linprog(np.ones(n+1), A_ub=-H, b_ub=-np.ones(n+1),
                              bounds=(1,None), method="highs-ds")
                assert res.success, res.message
                w = integer_ray(res.x, lambda w: min(w)>0 and min(H @ w)>0)
                print("HIT: adjacency lists, integer weights, exact gaps:",
                      [list(map(int,np.flatnonzero(row))) for row in G],
                      w.tolist(), (H @ w).tolist(), flush=True)
                return True, accounted + chunk_count - int(mu[ix].sum())
            assert np.max(y @ H) <= 0 and np.max(y) > 0
            assert apply(y) > 0
            for perm in perms[1:]:
                apply(np.r_[y[perm],y[n]])

        accounted += chunk_count - int(mu[ix].sum())
        if len(ix):
            break
        chunks += 1
        at = end

    print("edit", edit, "labeled attachments excluded:", accounted, "/", 3**18,
          "completed chunks:", chunks, "attachment LPs:", lp_calls,
          "useful attachment duals:", len(scores), flush=True)
    return False, accounted

edits = [(0,2,0,False),(0,1,1,True),(2,1,0,False),(1,2,2,True)]
for i,j in itertools.permutations(range(3),2):
    for e in [(i,j,0,False)] + [(i,j,d,True) for d in range(3) if A[i][j] & (1<<d)]:
        if e not in edits:
            edits.append(e)

full = total = 0
for edit in edits:
    if time.monotonic() >= deadline:
        break
    F = seed(edit)
    if F is None:
        continue
    hit, excluded = search(F,edit)
    total += excluded
    full += int(excluded == 3**18)
    if hit or excluded != 3**18:
        break
print("complete unrestricted attachment families:", full,
      "exactly excluded labeled (seed,attachment) instances:", total, flush=True)
```
