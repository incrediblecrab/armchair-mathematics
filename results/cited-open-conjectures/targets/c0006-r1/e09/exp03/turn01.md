```python
from itertools import combinations, combinations_with_replacement
from hashlib import sha256
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
n = 26
V = range(n)
pairs = list(combinations(V, 2))

# Choose solver phases, not constraints, by expanding the supplied 22-vertex witness.
base = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111111111101010010001111111111000101111111101011110111110000000111111000111111111000011111111110011111111111000011110001111001010010101010000000"
assert len(base) == 231
blue = np.ones((22, 22), dtype=np.int64)
for (i, j), bit in zip(combinations(range(22), 2), base):
    blue[i, j] = blue[j, i] = int(bit == "0")

def ap7_count(B):
    L = R = B
    for _ in range(5):
        L, R = (B * (R[::-1].cumsum(axis=0)[::-1] - R),
                B * (L.cumsum(axis=1) - L))
    return int(L.sum())

best = None
for extra in combinations_with_replacement(range(22), 4):
    labels = np.repeat(np.arange(22), 1 + np.bincount(extra, minlength=22))
    B = np.triu(blue[np.ix_(labels, labels)], 1)
    score = ap7_count(B)
    if best is None or score < best:
        best, seed, chosen = score, B.copy(), extra
        if best == 0:
            break
print("phase hint: duplicated originals (1-based)", tuple(i+1 for i in chosen),
      "blue AP7 count", best, flush=True)

F, phase = [], []
def var(value):
    v = len(phase) + 1
    phase.append(v if value else -v)
    return v

X = {(i,j): var(not seed[i,j]) for i,j in pairs}  # positive = red

# Exact global earliest-blue-predecessor literals.
P = {}
for i,j in pairs:
    p = P[i,j] = var(seed[i,j] and not seed[:i,j].any())
    F.append([-p, -X[i,j]])
    F.extend([-p, X[a,j]] for a in range(i))
    F.append([p, X[i,j]] + [-X[a,j] for a in range(i)])

# T[i,j] is forced by any increasing two-edge red path i -> h -> j.
T = {}
for i,j in pairs:
    if j-i >= 2:
        t = T[i,j] = var(any(not seed[i,h] and not seed[h,j] for h in range(i+1,j)))
        F.extend([-X[i,h], -X[h,j], t] for h in range(i+1,j))
for i,j in pairs:
    F.extend([-X[i,j], -T[i,h], -T[h,j]] for h in range(i+2,j-1))

# Blue traversal a,g,b,f,c,e,d for a<b<c<d<e<f<g.
# K[c,f] is forced by c<d<e<f with ce,de blue.
K = {}
for c in V:
    for f in range(c+3,n):
        e = f-1
        prev = K.get((c,e))
        k = K[c,f] = var((prev and phase[prev-1] > 0) or
                         (seed[c,e] and seed[c+1:e,e].any()))
        if prev:
            F.append([-prev,k])
        F.extend([X[c,e], X[d,e], k] for d in range(c+1,e))

# W[b,f] is forced by g>f with bg blue and b not its earliest blue predecessor.
W = {}
for b in range(1,n):
    for f in range(n-2,b+3,-1):
        g = f+1
        prev = W.get((b,g))
        w = W[b,f] = var((prev and phase[prev-1] > 0) or
                         (seed[b,g] and phase[P[b,g]-1] < 0))
        if prev:
            F.append([-prev,w])
        F.append([X[b,g], P[b,g], w])
        F.extend([-w, X[b,f], X[c,f], -K[c,f]] for c in range(b+1,f-2))

cuts = []
for D in combinations(V,3):
    left = [v for v in V if v not in D]
    cuts.append([P[u,v] for h,u in enumerate(left) for v in left[h+5:]])
F.extend(cuts)
assert len(X) == 325 and len(cuts) == 2600 and all(len(c) == 171 for c in cuts)
digest = sha256()
for c in F:
    digest.update((" ".join(map(str,c))+" 0\n").encode())
print("variables, clauses, clause-stream SHA256:", len(phase), len(F), digest.hexdigest(),
      flush=True)

def certificate(bits):
    R = np.zeros((n,n), dtype=bool)
    for (i,j), bit in zip(pairs,bits,strict=True):
        R[i,j] = R[j,i] = bit == "1"
    red = sum(1 for a,b,c,d,e in combinations(V,5)
              if R[a,b] and R[b,c] and R[c,d] and R[d,e] and R[e,a])
    paths = sum(1 for a,b,c,d,e,f,g in combinations(V,7)
                if not (R[a,g] or R[g,b] or R[b,f] or R[f,c] or R[c,e] or R[e,d]))
    print("bits (lex pairs, 1=red):", bits)
    print("red MC5 / 65780:", red, "blue AP7 / 657800:", paths, flush=True)
    assert red == paths == 0
    masks = []
    for a,b,c,d,e,f in combinations(V,6):
        if not (R[f,a] or R[a,e] or R[e,b] or R[b,d] or R[d,c]):
            assert R[:a,f].all()
            masks.append(sum(1<<v for v in (a,b,c,d,e,f)))
    masks = np.array(masks,dtype=np.int32)
    counts = [int(np.count_nonzero((masks & sum(1<<v for v in D)) == 0))
              for D in combinations(V,3)]
    print("reflected AP6 total:", len(masks),
          "surviving copies over all deleted triples, min/max:", min(counts), max(counts),
          flush=True)
    assert min(counts) > 0

with Solver(name="g4", bootstrap_with=F, with_proof=True) as s:
    s.set_phases(phase)
    timer = Timer(max(1, 245-(monotonic()-start)), s.interrupt)
    timer.start()
    try:
        result = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("SAT result:", result, "statistics:", s.accum_stats(), flush=True)
    if result is True:
        model = set(s.get_model())
        certificate("".join("1" if X[ij] in model else "0" for ij in pairs))
    elif result is None and best == 0:
        certificate("".join("0" if seed[ij] else "1" for ij in pairs))
    elif result is False:
        proof = s.get_proof()
        h, steps, empty = sha256(), 0, False
        with Solver(name="m22", bootstrap_with=F) as checker:
            for line in proof:
                if line.startswith("d"):
                    continue
                clause = list(map(int,line.split()))
                assert clause.pop() == 0
                consistent, _ = checker.propagate(assumptions=[-x for x in clause])
                assert not consistent, ("non-RUP addition", steps, clause)
                h.update((" ".join(map(str,clause+[0]))+"\n").encode())
                steps += 1
                if not clause:
                    empty = True
                    break
                checker.add_clause(clause)
        assert empty
        print("checked RUP additions through empty:", steps, "SHA256:", h.hexdigest())
```
