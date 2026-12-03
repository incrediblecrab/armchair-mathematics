```python
from itertools import combinations, product
import numpy as np

def digits(p):
    return (np.arange(p**5, dtype=np.int32)[:, None] // (p**np.arange(5, dtype=np.int32))) % p

P = 3**np.arange(5, dtype=np.int32)
D, T = digits(3), digits(9)
W = D.sum(axis=1)
add = ((D[:, None] + D[None, :]) % 3) @ P
neg = (-D % 3) @ P
scale = np.stack((np.zeros(243, dtype=np.int32), np.arange(243, dtype=np.int32), neg))
targets = (127, 130, 132, 135)
weighted_unmarked = weighted_core = 0

for f, A, mult, domains in [
    ([1,3,9,27,161], [0,0,0,0,121], 600,
     [[0,15,21,33,45,57,63],[0,11,19,29,45,55,63],[0,5,7,29,33,55,57],
      [0,5,7,11,15,19,21],[81,121,164,168,180,216]]),
    ([1,3,9,27,201], [0,0,0,0,162], 2400,
     [[0,15,21,33,45,57,63],[0,11,19,29,45,55,63],[0,5,7,29,33,55,57],
      [0,5,7,11,15,19,21],[2,122,162,167,173,191]]),
    ([3,9,27,81,121], [0,0,0,0,2], 600,
     [[0,45,63,99,135,171,189],[0,33,57,87,135,165,189],[0,15,21,87,99,165,171],
      [0,15,21,33,45,57,63],[2,4,10,28,82,122]]),
]:
    F9 = (D[f] + 3*D[A]).T
    n = (-D @ F9.T % 3) @ P
    highlen = W[None, :] + W[add[:, n]]
    H = np.array([np.bincount(h, minlength=21) for h in highlen], dtype=np.int32)
    assert np.all(H.sum(axis=1) == 243) and H[0,15] == 0
    live = np.array(list(product(*domains)), dtype=np.int32)
    assert len(live) == 14406
    print("F9 column codes", f, "tested lifts after singleton screen:", len(live), flush=True)

    for s in range(2, 6):
        for J in combinations(range(5), s):
            if not len(live):
                break
            variants, inv = np.unique(live[:, list(J)], axis=0, return_inverse=True)
            inv = inv.reshape(-1)
            possible = np.ones(len(variants), dtype=bool)
            patterns = np.array(list(product(range(1,9), repeat=s)), dtype=np.int32)
            for i in range(0, len(patterns), 128):
                ix = np.flatnonzero(possible)
                if not len(ix):
                    break
                u = patterns[i:i+128]
                raw = -u @ F9[:, list(J)].T
                lo = u.sum(axis=1) + (raw % 9).sum(axis=1)
                carry = ((raw // 9) % 3) @ P
                z = np.zeros((len(u),len(ix)), dtype=np.int32)
                for j in range(s):
                    z = add[z, scale[(u[:,j]%3)[:,None], variants[ix,j][None,:]]]
                b = add[carry[:,None], neg[z]]
                hit = np.zeros(len(ix), dtype=bool)
                for ell in targets:
                    ok = np.flatnonzero(((ell-lo) % 9 == 0) & (ell >= lo) & (ell-lo <= 180))
                    if len(ok):
                        hit |= (H[b[ok], ((ell-lo[ok])//9)[:,None]] > 0).any(axis=0)
                possible[ix[hit]] = False
            live = live[possible[inv]]
        print("  remaining after unmarked low-digit support <=", s, ":", len(live), flush=True)
    weighted_unmarked += mult*len(live)
    assert len(live) < 100, "Batch the marked stage if many lifts remain."

    for B in live:
        F = F9 + 9*D[B].T
        total = np.zeros(4, dtype=np.int64)
        example = None
        for e1,e2 in product(range(2),repeat=2):
            raw = -(T + e2) @ F.T - e1
            lo = T.sum(axis=1) + (raw % 9).sum(axis=1) + e1 + e2
            carry = ((raw // 9) % 3) @ P
            num = np.zeros(4, dtype=np.int64)
            for k,ell in enumerate(targets):
                ok = np.flatnonzero(((ell-lo)%9 == 0) & (ell>=lo) & (ell-lo<=180))
                h = (ell-lo[ok])//9
                cnt = H[carry[ok],h]
                num[k] = cnt.sum()
                if example is None and np.any(cnt):
                    i = np.flatnonzero(cnt)[0]
                    j = ok[i]
                    v = D[np.flatnonzero(highlen[carry[j]] == h[i])[0]]
                    t = T[j] + 9*v
                    a = (-(F @ (t+e2)) - e1) % 27
                    assert int(a.sum()+t.sum()+e1+e2) == ell
                    assert not np.any((a+e1+F@(t+e2))%27)
                    example = (ell,e1,e2,a.tolist(),t.tolist())
            if (e1,e2) == (0,0):
                assert not np.any(num)
            total += num
        assert total[0] == total[3] and total[1] == total[2]
        print("  B column codes", B.tolist(), "core count vectors at", targets, total.tolist(),
              "witness (length,marks,a,t):", example, flush=True)
        if not np.any(total):
            weighted_core += mult
    print("  orbit multiplicity:", mult)
print("Ordered mod-27 lifts missing all four lengths: unmarked / full core:",
      weighted_unmarked, "/", weighted_core)
```
