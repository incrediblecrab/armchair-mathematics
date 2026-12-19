```python
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

def mixed(q, budget):
    start = monotonic()
    t, L, u = 2*q, 12*q-4, q*q
    full = (1 << u)-1

    # For each possible row capacity M, form the exact set A(M) of low
    # sums of t-term selections. Four prefix unions implement x <= M.
    P = np.zeros((t,)*4, dtype=np.uint64)
    for a in range(t+1):
        for b in range(t-a+1):
            for c in range(t-a-b+1):
                d = t-a-b-c
                if max(a,b,c,d) < t:
                    g = ((c+d)%q)*q + (b+d)%q
                    P[a,b,c,d] = np.uint64(1 << g)
    for axis in range(4):
        np.bitwise_or.accumulate(P, axis=axis, out=P)

    # A row containing 0 in A already excludes its profile:
    # after removing its t-zero, twice use Lemma 2.1 exactly as at q=2.
    # D=6q-3, so each application needs just 8q-4 terms and gives
    # a zero of length t, 2t or 3t. Multiplicity >=t also gives a t-zero.
    rep = defaultdict(dict)
    counts = Counter()
    for M in np.ndindex(P.shape):
        mask = int(P[M])
        if not mask & 1:
            s = sum(M)
            rep[s].setdefault(mask, M)
            counts[s] += 1
    lengths = sorted(rep, reverse=True)
    total = sum(counts[a]*counts[b]*counts[c]*counts[L-a-b-c]
                for a,b,c in product(lengths, repeat=3))
    # For each length keep only inclusion-minimal masks. A cover of
    # these is a cover of every row of that length.
    A = {}
    for s, D in rep.items():
        keep = []
        for mask in sorted(D, key=int.bit_count):
            if not any((old & mask) == old for old in keep):
                keep.append(mask)
        A[s] = keep
    print("q, max row, profiles after row filter, minimal masks by length:",
          q, max(lengths), total, [(s,len(A[s])) for s in sorted(A)], flush=True)

    def bits(x):
        while x:
            b = x & -x
            yield b.bit_length()-1
            x -= b

    neg = [((-i//q)%q)*q + (-i)%q for i in ()]  # filled by coordinates below
    neg = [((-(i//q))%q)*q + (-(i%q))%q for i in range(u)]
    @lru_cache(maxsize=60000)
    def reflect(B):
        return sum(1 << neg[i] for i in bits(B))
    colmask = [sum(((1 << k)-1) << (j*q) for j in range(q)) for k in range(q+1)]
    def translate(B, dy, dx):
        cols = colmask[q-dx]
        B = ((B & cols) << dx) | ((B & (full ^ cols)) >> (q-dx))
        k = dy*q
        return ((B << k) & full) | (B >> (u-k))
    @lru_cache(maxsize=80000)
    def need(B,C):
        if B.bit_count()+C.bit_count() > u:
            return full
        if B.bit_count() > C.bit_count():
            B,C = C,B
        R = 0
        C = reflect(C)
        for i in bits(B):
            j = neg[i]
            R |= translate(C,j//q,j%q)
            if R == full:
                break
        return R

    @lru_cache(maxsize=80000)
    def miss(s, U):
        if U == full and s >= t:
            return ()
        return tuple(v for v in A[s] if not (v & U))

    # Three rows supplying t terms each automatically satisfy both high
    # congruences, whichever three they are. Try all four triples.
    # Row lengths may be sorted because this sufficient test is symmetric.
    shapes = [(a,b,c,L-a-b-c) for a,b,c in product(lengths, repeat=3)
              if a>=b>=c>=L-a-b-c>=0 and L-a-b-c in A]
    done = 0
    for a,b,c,d in shapes:
        for i,B in enumerate(A[a]):
            if monotonic()-start > budget:
                print("TIME LIMIT; completed length shapes:",done,"of",len(shapes),flush=True)
                return
            for C in (A[b][i:] if a==b else A[b]):
                U = need(B,C)
                candidates = miss(c,U)
                if not candidates or not miss(d,U):
                    continue
                for E in candidates:
                    V = U | need(B,E) | need(C,E)
                    survivors = miss(d,V)
                    if survivors:
                        masks = (B,C,E,survivors[0])
                        M = tuple(rep[s][v] for s,v in zip((a,b,c,d),masks))
                        print("first residual profile (NOT a counterexample):", M,
                              "shapes completed",done,"of",len(shapes),flush=True)
                        return
        done += 1
    print("EXHAUSTED all", done, "length shapes; every profile has a",
          6*q,"-term zero sum",flush=True)

mixed(4,65)
mixed(8,175)
```
