```python
import itertools
from functools import lru_cache

import numpy as np

# Test a simpler sufficient certificate for the SAME two-pair family.
# Let Q be the largest number of small entries before a row's first pair.
# Choose one agent attaining Q, give her EVERY item after Q, and enumerate
# only the 3^Q assignments up to Q. Does even this policy always work?
alphabet = (-2, -1, 1, 2)

@lru_cache(None)
def early(row):
    if not row:
        return 1
    t = len(row)
    prev = early(row[:-1])
    out = 0
    for s in range(1 << t):
        if not (prev >> (s % (1 << (t-1))) & 1):
            continue
        own = sum(v for j, v in enumerate(row) if s >> j & 1)
        repair = max([0] + [-v if s >> j & 1 else v for j, v in enumerate(row)])
        if 3 * (own + repair) >= sum(row):
            out |= 1 << s
    return out

def minimal(reps):
    kept = {}
    for p in sorted(reps, key=lambda x: (x.bit_count(), x)):
        if not any((k & p) == k for k in kept):
            kept[p] = reps[p]
    return kept

E = []
for q in range(7):
    reps = {}
    for row in itertools.product(alphabet, repeat=q):
        reps.setdefault(early(row), row)
    E.append(minimal(reps))

def layouts(q):
    for b, c, d in itertools.combinations(range(q+1, 10), 3):
        for p, n in ((q,b), (b,q)):
            for P, N in ((c,d), (d,c)):
                yield p, n, P, N

def nonrecipient(q, Q):
    # This agent never receives anything after Q. Test the two implications
    # "own negative => own positive" on her entire ten-item ownership mask.
    end = {}
    for L in layouts(q):
        p, n, P, N = L
        flags = sum(1 << s for s in range(1 << Q)
                    if (not (s >> n & 1) or s >> p & 1)
                    and (not (s >> N & 1) or s >> P & 1))
        end.setdefault(flags, L)
    end = minimal(end)
    out = {}
    for f, row in E[q].items():
        # Repeat the early mask profile for each possible ownership pattern
        # on items q+1,...,Q (bit positions in a profile index ownership masks).
        lifted = f * sum(1 << (k * (1 << q)) for k in range(1 << (Q-q)))
        for g, L in end.items():
            out.setdefault(lifted & g, (row, L))
    return minimal(out)

def brute(profiles, Q):
    return sum(all(f >> sum(1 << t for t, i in enumerate(hist) if i == j) & 1
                   for j, f in enumerate(profiles))
               for hist in itertools.product(range(3), repeat=Q))

all_results = []
zeros = []
for Q in range(7):
    K = 1 << Q
    A = [nonrecipient(q, Q) for q in range(Q+1)]
    H = list(E[Q])  # the distinguished agent owns both endpoints of each pair
    third = np.array([[(f >> s) & 1 for f in H] for s in range(K)],
                     dtype=np.uint16)
    F = list(dict.fromkeys(f for group in A for f in group))
    index = {f: j for j, f in enumerate(F)}
    groups = [np.array([index[f] for f in group]) for group in A]
    chunks = [np.array([(f >> k) & 255 for f in F]) for k in range(0, K, 8)]
    C = np.empty((len(F), len(F)), dtype=np.uint16)
    arglast = np.empty(C.shape, dtype=np.uint16)
    for i, f in enumerate(F):
        # If b is the second agent's mask, every compatible first-agent mask
        # a determines the third agent's mask exactly. Count for all H at once.
        conditional = np.zeros((K, len(H)), dtype=np.uint16)
        for b in range(K):
            comp = (K-1) ^ b
            a = comp
            while True:
                if f >> a & 1:
                    conditional[b] += third[comp ^ a]
                if a == 0:
                    break
                a = (a-1) & comp
        # Sum conditional[b] over b permitted by each second-agent profile.
        # Lookup tables only batch integer addition; no count exceeds 729.
        S = np.zeros((len(F), len(H)), dtype=np.uint16)
        for k, ids in zip(range(0, K, 8), chunks):
            block = conditional[k:k+8]
            lut = np.zeros((1 << len(block), len(H)), dtype=np.uint16)
            for bit, v in enumerate(block):
                z = 1 << bit
                lut[z:2*z] = lut[:z] + v
            S += lut[ids]
        C[i] = S.min(axis=1)
        arglast[i] = S.argmin(axis=1)
    assert np.array_equal(C, C.T)
    local = []
    for q in range(Q+1):
        for r in range(q, Q+1):
            V = C[np.ix_(groups[q], groups[r])]
            ii, jj = np.unravel_index(V.argmin(), V.shape)
            i, j = groups[q][ii], groups[r][jj]
            f, g, h = F[i], F[j], H[arglast[i,j]]
            v = int(V[ii,jj])
            assert brute((f,g,h), Q) == v
            rec = (v, (q,r,Q), A[q][f], A[r][g], E[Q][h])
            local.append(rec)
            all_results.append(rec)
            if not v:
                zeros.append(rec)
    print("Q", Q, "classes", len(local), "profiles for nonsuffix agents", len(F),
          "min/max of class minima", min(x[0] for x in local),
          max(x[0] for x in local), "positive classes", sum(x[0]>0 for x in local),
          flush=True)

print("classes covered by constant suffix:", len(all_results)-len(zeros), "/ 84")
print("global minimum with attaining profile descriptions:", min(all_results))
print("classes where stronger certificate fails:", [x[1] for x in zeros])
if zeros:
    print("example failure of this certificate ONLY:", zeros[0])
```
