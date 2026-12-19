```python
from collections import Counter
from itertools import batched
from math import comb
import numpy as np

def compositions(n, weights, bounds):
    if len(weights) == 1:
        a, b = divmod(n, weights[0])
        if b == 0 and a <= bounds[0]:
            yield (a,)
        return
    for a in range(min(n // weights[0], bounds[0]) + 1):
        for tail in compositions(n - a * weights[0], weights[1:], bounds[1:]):
            yield (a,) + tail

def search(q, r, s):
    d = q // 2
    w = (r // 2, r // 2, s // 2, s // 2, 1, 1)
    o = (q, q, d, d, q, d)
    D = 1 + r*(q-1) + s*(d-1)
    k = (D+q-1)//q
    T, L = k*q, k*q+D-1
    bits = 1 << np.arange(6)
    packet_weights = tuple(wi*oi//d for wi, oi in zip(w, o))
    rows = []
    for x in range(q):
        y = (r+s-1)*x % d
        rows.append(((-x-2*y)%q, (-x+2*y)%q,
                     (-x-y)%d, (-x+y)%d, x, y))
    z = np.array(rows)
    R = z @ w
    assert np.all(R % d == 0)
    odd = (T-R) % q != 0
    dp = [1] + [0]*L
    for wi in w:
        for i in range(wi, L+1):
            dp[i] += dp[i-wi]
    total = dp[L]
    row0_misses = single = bad = 0

    # Write each multiplicity as order*packets + order-1-deficit.
    # Row zero works whenever the whole packets have total length >= T:
    # any even target in d-units up to their total is attainable.
    # Hence a miss has weighted deficit < q+d-2 and congruent to d-2 mod d.
    for H in (d-2, q-2):
        residue_length = D-1+q+d-2-H
        units = (L-residue_length)//d
        assert L-residue_length == units*d
        signatures = Counter()
        example = {}
        for p in compositions(units, packet_weights, (units,)*6):
            mask = sum(1 << i for i in range(6) if p[i])
            Q = sum(w[i]*p[i] for i in (2, 3, 5))
            # A row can borrow at most one short packet per short generator.
            key = mask, min(Q, s+2)
            signatures[key] += 1
            example[key] = p

        deficits = compositions(H, w, tuple(oi-1 for oi in o))
        for chunk in batched(deficits, 2048):
            base = np.array(o)-1-np.array(chunk)
            borrow = z[None,:,:] > base[:,None,:]
            needmask = borrow @ bits
            lost_units = borrow @ packet_weights
            short_used = borrow @ (0, 0, w[2], w[3], 0, 1)
            possible = (R <= T) & (R + (units-lost_units)*d >= T)
            row0_misses += len(chunk)*sum(signatures.values())
            for (mask, Q), freq in signatures.items():
                ok = possible & ((needmask & ~mask) == 0) & (~odd | (short_used < Q))
                nr = np.count_nonzero(ok, axis=1)
                single += int(np.count_nonzero(nr == 1))*freq
                bad += int(np.count_nonzero(nr == 0))*freq
                if np.any(nr == 0):
                    i = int(np.flatnonzero(nr == 0)[0])
                    cap = base[i] + np.array(o)*example[mask, Q]
                    assert int(cap @ w) == L
                    print("CANDIDATE q,r,s,D,k,T,L:", q,r,s,D,k,T,L,
                          "capacities (e+,e-,f+,f-,u,v):", cap.tolist())
                    for x, row in enumerate(z):
                        rem = cap-row
                        P = sum(w[j]*(int(rem[j])//q) for j in (0,1,4))
                        Qactual = sum(w[j]*(int(rem[j])//d) for j in (2,3,5))
                        print("row", x, row.tolist(), "R,P,Q =", int(R[x]),P,Qactual,
                              "negative capacity:", bool(np.any(rem < 0)))
                    return None
    return total, row0_misses, single, bad

for q, ranks in [(8, range(2, 17, 2)), (16, range(2, 11, 2)),
                 (32, range(4, 11, 2))]:
    totals = [0]*4
    cases = 0
    for r in ranks:
        for s in ranks:
            D = 1 + r*(q-1) + s*(q//2-1)
            k = (D+q-1)//q
            if k & (k-1) == 0:
                continue
            result = search(q,r,s)
            if result is None:
                raise SystemExit
            if (r,s) == (2,2):
                L = k*q+D-1
                assert result[0] == comb(L+5,5)
                print("BASE", (q,r,s), "D,k,T,L", (D,k,k*q,L),
                      "total,row0_misses,one_row_among_misses,bad", result, flush=True)
            cases += 1
            totals = [a+b for a,b in zip(totals,result)]
    print("GRID q,ranks,cases:", q, list(ranks), cases,
          "total,row0_misses,one_row_among_misses,bad:", totals, flush=True)
```
