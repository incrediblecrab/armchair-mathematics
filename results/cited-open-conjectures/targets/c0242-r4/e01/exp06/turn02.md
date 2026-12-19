```python
from itertools import combinations, chain
from math import comb
from time import monotonic
import numpy as np

P = (1 << 56) - 5
T = range(273, 321)

def binomials(N):
    b = 1
    for k in range(N + 1):
        yield b
        b = b * (N - k) // (k + 1)

def indices(s):
    triples = chain.from_iterable(combinations(range(s), 3))
    return np.fromiter(triples, np.int16, count=3*comb(s, 3)).reshape(-1, 3)

def hashes(v, ix):
    return (v[ix[:, 0]] + v[ix[:, 1]] + v[ix[:, 2]]) % P

def run():
    start = monotonic()
    rows = {}
    for t in T:
        n = 30*t + 4
        rows[t] = np.fromiter((b % P for b in binomials(n-2)), np.uint64, n-1)

    cases = profiles = modular = high = 0
    cache = {}
    for m in range(92, 769, 2):
        ne, no = (m//2-1)//2, (m//2)//2
        cache = {s: cache[s] if s in cache else indices(s) for s in {ne, no}}
        ie, io = cache[ne], cache[no]
        pair_count = len(ie)*len(io)
        for t in T:
            n = 30*t + 4
            if m*m < n:
                continue
            h = n//2
            j = h-1
            b = rows[t]
            assert ((len(b)+m-1)//m)*(P-1) < 1 << 64
            folded = np.pad(b, (0, (-len(b)) % m)).reshape(-1, m).sum(axis=0) % P
            L = np.roll(folded, -j)
            H = (np.roll(L, 1) + 2*L + np.roll(L, -1)) % P
            if cases == 0:
                direct = [0]*m
                for k, v in enumerate(binomials(n)):
                    direct[(k-h) % m] += v
                assert H.tolist() == [v % P for v in direct]

            he = hashes(H[2:m//2:2], ie)
            ho = hashes(H[1:m//2:2], io)
            keys = np.concatenate((2*he, 2*ho+1))
            keys.sort(kind="stable")
            mixed = (keys[1:] ^ keys[:-1]) == 1
            for key in keys[:-1][mixed]:
                residue = int(key)//2
                ei = np.flatnonzero(he == residue)
                oi = np.flatnonzero(ho == residue)
                modular += len(ei)*len(oi)
                low, top = [0]*m, [0]*m
                for k, v in enumerate(binomials(n-2)):
                    low[(k-j) % m] += v
                for k, v in enumerate(binomials(n)):
                    top[(k-h) % m] += v
                for a in ei:
                    E = tuple(2+2*int(i) for i in ie[a])
                    for bidx in oi:
                        O = tuple(1+2*int(i) for i in io[bidx])
                        if sum(top[r] for r in E) != sum(top[r] for r in O):
                            continue
                        high += 1
                        if sum(low[r] for r in E) != sum(low[r] for r in O):
                            continue
                        selected = {s*r % m for r in E+O for s in (-1, 1)}
                        assert len(selected) == 12 and 0 not in selected
                        M = [0]*4
                        for k, v in enumerate(binomials(n)):
                            if (k-h) % m in selected:
                                z = -v if k % 2 else v
                                for d in range(4):
                                    M[d] += z
                                    z *= k
                        assert M == [0]*4
                        print("CERTIFICATE", t, n, m, E, O, M, flush=True)
                        return
            cases += 1
            profiles += pair_count
        elapsed = monotonic()-start
        if m % 64 == 0 or m == 768 or elapsed >= 240:
            print("all admissible even periods through", m, "t=273..320",
                  "cases", cases, "profiles", profiles, "modular top matches", modular,
                  "integer top matches", high, "joint matches", 0,
                  "seconds", round(elapsed, 1), flush=True)
        if elapsed >= 240:
            break

run()
```
