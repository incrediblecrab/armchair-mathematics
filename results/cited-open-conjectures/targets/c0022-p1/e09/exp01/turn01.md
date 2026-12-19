```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
import numpy as np
from sympy import divisors, factorint

def field(m):
    q, N = 1 << m, (1 << m) - 1
    primes = tuple(map(int, factorint(N)))
    def mul(a, b, p):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= p
        return z
    def xp(n, p):
        a, z = (2 if m > 1 else 1), 1
        while n:
            if n & 1:
                z = mul(z, a, p)
            a = mul(a, a, p)
            n >>= 1
        return z
    p = next(p for p in range(q + 1, 2*q, 2)
             if xp(N, p) == 1 and all(xp(N//l, p) != 1 for l in primes))
    ex = np.empty(N, dtype=np.int32)
    a = 1
    for j in range(N):
        ex[j] = a
        a <<= 1
        if a >= q:
            a ^= p
    assert a == 1 and np.unique(ex).size == N
    mask = 0
    for j in range(m):
        tr = 0
        for l in range(m):
            tr ^= int(ex[(j*(1 << l)) % N])
        assert tr in (0, 1)
        mask |= tr << j
    v = ex & mask
    for shift in (16, 8, 4, 2, 1):
        v ^= v >> shift
    sign = 1 - 2*(v & 1)
    assert int(sign.sum()) == -1
    return p, ex, sign

def reps(m, e, r):
    # Shift a member to zero; then quotient by all remaining shifts and squarings.
    if r == 1:
        yield (0,)
        return
    seen = set()
    for tail in combinations(range(1, e), r-1):
        A = (0,) + tail
        if A in seen:
            continue
        B = A
        for _ in range(m):
            for b in B:
                seen.add(tuple(sorted((x-b) % e for x in B)))
            B = tuple((2*x) % e for x in B)
        yield A

def fwht(v):
    a = np.array(v, dtype=np.int64, copy=True)
    h = 1
    while h < len(a):
        b = a.reshape(-1, 2*h)
        left = b[:, :h].copy()
        b[:, :h] += b[:, h:]
        b[:, h:] = left - b[:, h:]
        h *= 2
    return a

def verify(m, ex, sign, e, A, w, W):
    N, d = len(ex), len(W)-1
    shell_coset = np.searchsorted(W, w)
    shell = np.zeros(N+1, dtype=np.int32)
    shell[ex] = np.tile(shell_coset, N//e)
    steps = np.flatnonzero(shell == 1)
    k = len(steps)
    spec = fwht(shell == 1)
    mult_k = int(np.count_nonzero(spec == k))
    codim = mult_k.bit_length()-1
    assert mult_k == 1 << codim
    rank = m-codim
    theta = int(spec[spec < k].max())
    j = np.arange(e, dtype=np.int32)
    freq = np.zeros(e, dtype=np.int32)
    for l in range(m):
        freq |= ((1-sign[(j+l) % N])//2) << l
    actual = np.flatnonzero(spec[freq] == theta)
    sep = np.array_equal(actual, np.array(A))
    mismatch = None if sep else (
        len(actual), min(set(map(int, actual)).symmetric_difference(A)))
    profiles, first = [None]*(d+1), [None]*(d+1)
    profiles[0] = (0, 0, k)
    fail = None
    # Multiplication by H fixes every proposed shell and is transitive on each coset.
    for j, hh in enumerate(shell_coset):
        h = int(hh)
        counts = np.bincount(shell[int(ex[j]) ^ steps], minlength=d+1)
        bad = next((int(t) for t in np.flatnonzero(counts) if abs(int(t)-h)>1), None)
        if bad is not None:
            fail = ("jump", j, h, bad, int(counts[bad]))
            break
        row = (int(counts[h-1]), int(counts[h]), int(counts[h+1]) if h<d else 0)
        if row[0] == 0 or (h < d and row[2] == 0):
            fail = ("missing adjacent layer", j, h, row)
            break
        if profiles[h] is not None and profiles[h] != row:
            fail = ("nonuniform", h, first[h], profiles[h], j, row)
            break
        profiles[h], first[h] = row, j
    result = dict(k=k, rank=rank, theta=theta, theta_characters_equal_T=sep,
                  mismatch_cosets=mismatch, shell_failure=fail)
    if fail is None:
        assert all(row is not None for row in profiles)
        result["array"] = (tuple(row[2] for row in profiles[:-1]),
                           tuple(row[0] for row in profiles[1:]))
    if rank == m and sep and fail is None:
        length = len(A)*(N//e)
        U = tuple(Fraction(length-2*v, length) for v in W)
        assert U[1] == Fraction(theta,k)
        for h, (c,a,b) in enumerate(profiles):
            assert theta*U[h] == (c*U[h-1] if h else 0) + a*U[h] + (b*U[h+1] if h<d else 0)
        result["cosines"] = tuple(map(str, U))
        result["eligible_scores"] = tuple(str(Fraction(i*i*W[1], W[i]))
                                          for i in range(d//2+1, d+1))
    return result

stats = {r: Counter() for r in (1,2,3)}
near, survivors, witnesses = {}, [], []
for m in range(1, 21):
    p, ex, sign = field(m)
    N = len(ex)
    for e in map(int, divisors(N)):
        n = N//e
        # Exact Walsh transform of 1_H at x=alpha^j, using Tr(xt).
        period = sign.reshape(n, e).sum(axis=0, dtype=np.int64)
        for r in (1,2,3):
            if r > e or (r > 1 and e > 32):
                continue
            st = stats[r]
            for A in reps(m, e, r):
                st["presentations"] += 1
                if r == 3 and e % 3 == 0 and A == (0,e//3,2*e//3):
                    st["already_single"] += 1
                    continue
                walsh = period.copy()
                for a in A[1:]:
                    walsh += np.roll(period, -a)
                assert np.all((r*n-walsh) % 2 == 0)
                w = (r*n-walsh)//2
                if w.min() == 0:
                    continue
                st["spanning"] += 1
                W = (0,) + tuple(map(int, np.unique(w)))
                d = len(W)-1
                if d < 5:
                    continue
                st["d>=5"] += 1
                st["d<=m among d>=5"] += int(d <= m)
                st["max_d"] = max(st["max_d"], d)
                st["interior_comparisons"] += d-2-d//2
                end = d-1 if (d-1)**2*W[d] >= d*d*W[d-1] else d
                i = max(range(d//2+1, d-1), key=lambda h: Fraction(h*h, W[h]))
                ratio = Fraction(i*i*W[end], end*end*W[i])
                st["beats_d"] += int(i*i*W[d] > d*d*W[i])
                st["beats_d-1"] += int(i*i*W[d-1] > (d-1)**2*W[i])
                st["ties_best_endpoint"] += int(ratio == 1)
                desc = (m, hex(p), e, A, d, i, end, W[i], W[d-1], W[d])
                for key in [(r,"all")] + ([(r,"d<=m")] if d<=m else []):
                    if key not in near or ratio > near[key][0]:
                        near[key] = (ratio, desc)
                if (m,e,A) == (10,93,(0,)):
                    print("CONTROL", desc, "weights", W,
                          verify(m, ex, sign, e, A, w, W), flush=True)
                if ratio > 1:
                    st["beats_both"] += 1
                    v = verify(m, ex, sign, e, A, w, W)
                    survivors.append((desc, str(ratio), W, v))
                    if "cosines" in v:
                        witnesses.append(survivors[-1])
print("COUNTS", {r:dict(s) for r,s in stats.items()})
print("NEAREST (interior/best endpoint; m,poly,index,A,d,i,end,w_i,w_{d-1},w_d)")
for key, (ratio, desc) in sorted(near.items()):
    print(key, str(ratio), desc)
print("SURVIVOR_COUNT", len(survivors), "WITNESS_COUNT", len(witnesses))
for entry in survivors[:15]:
    print("SCORE_SURVIVOR", entry)
for entry in witnesses:
    print("VERIFIED_WITNESS", entry)
```
