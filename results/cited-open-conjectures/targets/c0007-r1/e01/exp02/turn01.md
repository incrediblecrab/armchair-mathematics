```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from random import Random
from math import comb
import numpy as np
from pysat.solvers import Minisat22

def search(n, k, p, w=10):
    start = monotonic()
    rng = Random(10000*n + p)
    def var(i, j):
        return (i % p)*w + j-i  # vertices 0,...,n-1; spans 1,...,w

    B = [[0]*n for _ in range(n)]
    byvar = [[] for _ in range(p*w)]
    for i in range(n):
        for j in range(i+1, min(n, i+w+1)):
            q = var(i,j)-1
            B[i][j] = 1 << q
            byvar[q].append((i,1 << j))

    ap = {tuple(sorted((-var(a,d), -var(b,d), -var(b,c))))
          for a,b,c,d in combinations(range(n),4) if d-a <= w}

    def pairmask(S):
        m = 0
        for i,j in combinations(S,2):
            m |= B[i][j]
        return m

    def bits(m):
        while m:
            t = m & -m
            yield t.bit_length()-1
            m ^= t

    # These are ordinary k-set clauses; repeated residue classes often
    # produce very short ones. Keep inclusion-minimal clauses in each batch.
    seeds = set()
    for residues in combinations(range(p),3):
        U = [i for i in range(n) if i % p in residues]
        batch = sorted({pairmask(S) for S in combinations(U,k)},
                       key=lambda m: (m.bit_count(),m))
        kept = []
        for m in batch:
            if not any((c & m) == c for c in kept):
                kept.append(m)
        seeds.update(kept)

    h = 1 << (w-1)
    lo = np.arange(h)
    compatible = [(lo & m) == 0 for m in range(h)]
    unit = 1 << n
    def maximum_independent(blue):
        # State bit s-1 records whether the vertex s positions back was
        # taken. High bits of the score count vertices; low bits recover S.
        x = np.full(2*h, -(1 << 60), dtype=np.int64)
        y = np.empty_like(x)
        x[0] = 0
        for j in range(n):
            inc = sum(1 << (s-1) for s in range(1,min(j,w)+1)
                      if blue & B[j-s][j])
            skip = np.maximum(x[:h],x[h:])
            y[::2] = skip
            take = x[:h] if inc & h else skip
            y[1::2] = np.where(compatible[inc & (h-1)],
                                take + unit + (1 << j), -(1 << 60))
            x,y = y,x
        score = int(x.max())
        S = list(bits(score % unit))
        assert len(S) == score // unit and not (pairmask(S) & blue)
        return S

    def shrink(m):
        # Delete a literal only if some actual k-set still has every
        # short pair in the remaining mask. Long pairs are always red.
        red = [((1 << n)-1) ^ ((1 << min(n,i+w+1))-1) for i in range(n)]
        qs = list(bits(m))
        for q in qs:
            for i,t in byvar[q]:
                red[i] |= t
        def has(V, need):
            if need == 1:
                return bool(V)
            while V.bit_count() >= need:
                t = V & -V
                V ^= t
                if has(V & red[t.bit_length()-1], need-1):
                    return True
            return False
        rng.shuffle(qs)
        for q in qs:
            for i,t in byvar[q]:
                red[i] ^= t
            if has((1 << n)-1,k):
                m ^= 1 << q
            else:
                for i,t in byvar[q]:
                    red[i] |= t
        return m

    def verify(blue):
        def edge(i,j):
            return bool(blue & B[i][j])
        ap4 = sum(edge(a,d) and edge(b,d) and edge(b,c)
                  for a,b,c,d in combinations(range(n),4))
        adj = [sum(1 << j for j in range(n) if edge(min(i,j),max(i,j)))
               for i in range(n)]
        @lru_cache(None)
        def alpha(V):
            if not V:
                return 0
            t = V & -V
            R = V ^ t
            return max(alpha(R), 1+alpha(R & ~adj[t.bit_length()-1]))
        return ap4, alpha((1 << n)-1)

    seen = set()
    best = n+1
    bestmask = None
    models = 0
    status = "TIME LIMIT"
    with Minisat22(bootstrap_with=sorted(ap)) as sat:
        def add(m):
            if m not in seen:
                seen.add(m)
                sat.add_clause([q+1 for q in bits(m)])
        for m in sorted(seeds):
            add(m)
        sat.set_phases(list(range(1,p*w+1)))
        while monotonic()-start < 65:
            sat.conf_budget(3000)
            ok = sat.solve_limited()
            if ok is None:
                continue
            if not ok:
                status = "UNSAT"
                break
            models += 1
            blue = sum(1 << (q-1) for q in sat.get_model() if 0 < q <= p*w)
            S = maximum_independent(blue)
            if len(S) < best:
                best,bestmask = len(S),blue
            if len(S) < k:
                status = "COUNTEREXAMPLE"
                break
            if comb(len(S),k) <= 64:
                samples = list(combinations(S,k))
            else:
                samples = [tuple(S[i:i+k]) for i in range(len(S)-k+1)]
                samples += [tuple(sorted(rng.sample(S,k))) for _ in range(40)]
            cuts = set()
            for T in samples:
                for shift in range(-T[0], min(p-T[0], n-T[-1])):
                    cuts.add(pairmask([i+shift for i in T]))
            violated = sorted((m for m in cuts if not (m & blue)),
                              key=lambda m: (m.bit_count(),m))
            assert violated
            for m in violated[:2]:
                add(shrink(m))
            for m in sorted(cuts):
                add(m)
    print(dict(n=n,k=k,p=p,w=w,status=status,ap_clauses=len(ap),
               seed_clauses=len(seeds),total_positive_clauses=len(seen),
               models=models), flush=True)
    if bestmask is not None:
        ap4, alpha = verify(bestmask)
        assert (ap4,alpha) == (0,best)
        rows = [(bestmask >> (r*w)) & ((1 << w)-1) for r in range(p)]
        print("best verified: AP4 =",ap4,"alpha =",alpha,
              "rows (bit s-1 = span s; row i mod p, zero-based i) =", rows,
              flush=True)

for n,k in [(25,8),(29,9)]:
    for p in (7,8):
        search(n,k,p)
```
