```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
Z = range(7)
bits = [1 << i for i in Z]
Bsets = [sum(b) for b in combinations(bits, 4)]
pc = np.array([m.bit_count() for m in range(128)], dtype=np.uint8)

# A cut is (L,S,R), |S|=3. U=L_X, J=R_X, I=L_Y, W=R_Y.
half = []
for d in range(4):
    a = [(l, r) for l in range(128) for r in range(128)
         if not l & r and (l | r).bit_count() == 7-d]
    half.append(np.asarray(a, dtype=np.uint8).T)
parts = []
for d in range(4):
    a, b = half[d], half[3-d]
    parts.append(np.vstack((np.repeat(a, b.shape[1], axis=1),
                            np.tile(b, a.shape[1]))))
U, J, I, W = np.hstack(parts)
keep = ((U | I) != 0) & ((J | W) != 0)
assert int(keep.sum()) == 364 * (2**11 - 2)

# mask records every free P cell that would cross the cut, including
# crossings in Y through the transpose. Such cells must all be zero
# for a separator witness or for a violation of strength.
mask = np.zeros(U.size, dtype=np.uint64)
need_B = np.zeros(U.size, dtype=np.uint8)
cols = []
for z, bit in enumerate(bits):
    row = (np.where(U & bit, J, 0) | np.where(W & bit, I, 0)).astype(np.uint8)
    col = (np.where(J & bit, U, 0) | np.where(I & bit, W, 0)).astype(np.uint8)
    assert not np.any(row & bit)
    mask |= row.astype(np.uint64) << (7*z)
    keep &= pc[row] <= 3
    need_B |= (pc[row] == 3).astype(np.uint8) * bit
    cols.append(pc[col])
U, J, I, W, need_B, mask = [v[keep] for v in (U, J, I, W, need_B, mask)]
cols = np.asarray(cols)[:, keep]
Fcross = U & W
print("row-feasible ordered cuts before fixing B:", len(U), flush=True)

def literals(m):
    while m:
        b = m & -m
        yield b.bit_length()
        m ^= b

def exact(s, vs, target):
    for a in combinations(vs, target+1):
        s.add_clause([-v for v in a])
    for a in combinations(vs, len(vs)-target+1):
        s.add_clause(list(a))

def optimize(B, deg, pools):
    masks = [np.unique(ms[((req & (127 ^ B)) == 0) &
                           ((fc & B) == 0)]).tolist() for req, fc, ms in pools]
    with Solver(name="m22") as s:
        for i in Z:
            exact(s, [1+7*i+j for j in Z if j != i], 4-int(bool(B & bits[i])))
            exact(s, [1+7*j+i for j in Z if j != i], 5-deg[i])

        # With no fixed crossing, strength requires a free crossing.
        for m in masks[0]:
            s.add_clause(list(literals(m)))

        # With just the specified fixed crossing, all free crossings
        # must vanish for this cut to witness that heavy arc.
        aux = {}
        active = []
        for e, options in enumerate(masks[1:]):
            if not options:
                continue
            act = 50+e
            active.append(act)
            ws = []
            for m in options:
                if m not in aux:
                    w = 56+len(aux)
                    aux[m] = w
                    for v in literals(m):
                        s.add_clause([-w, -v])
                ws.append(aux[m])
            s.add_clause([-act]+ws)

        for score in range(len(active), -1, -1):
            for acts in combinations(active, score):
                if s.solve(assumptions=list(acts)):
                    model = set(s.get_model())
                    P = [sum(bits[j] for j in Z if i != j and 1+7*i+j in model)
                         for i in Z]
                    return score, P
    return -1, None

def reachable(a, u, deleted):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        add = a[b.bit_length()-1] & ~(deleted | seen)
        todo |= add
        seen |= add
    return seen

def certificate(edges, B, t, P, score):
    H = edges + [(j,i) for i,j in edges] + [(t,t)]
    A = P[:] + [0]*7
    for i in Z:
        if B & bits[i]:
            A[i] |= 1 << (7+i)
        for j in Z:
            if P[i] & bits[j]:
                A[7+j] |= 1 << (7+i)
    for i,j in H:
        A[7+i] |= bits[j]
    rev = [sum(1 << i for i in range(14) if A[i] & (1 << j)) for j in range(14)]
    degrees = [(rev[i].bit_count(), A[i].bit_count()) for i in range(14)]
    assert degrees == [(5,4)]*7 + [(4,5)]*7
    deletions = [(sum(1 << i for i in S), S) for d in range(4)
                 for S in combinations(range(14), d)]
    for sm, S in deletions:
        live = 16383 ^ sm
        u = (live & -live).bit_length()-1
        assert reachable(A,u,sm) == reachable(rev,u,sm) == live
    witnesses = {}
    for i,j in H:
        u, v = 7+i, j
        A[u] ^= 1 << v
        witnesses[i,j] = next((S for sm,S in deletions
                                if not sm & ((1 << u) | (1 << v))
                                and not reachable(A,u,sm) & (1 << v)), None)
        A[u] ^= 1 << v
    assert all((witnesses[i,j] is None) == (witnesses[j,i] is None) for i,j in edges)
    assert sum(witnesses[e] is not None for e in edges+[(t,t)]) == score
    return dict(B=[i for i in Z if B & bits[i]], t=t, P_row_masks=P,
                degrees_in_out=degrees, strong_deletions=len(deletions),
                heavy_separators=witnesses)

for name, edges in [
    ("P4+P3", [(0,1),(1,2),(2,3),(4,5),(5,6)]),
    ("star+P3", [(0,1),(0,2),(0,3),(4,5),(5,6)])
]:
    E = set(edges)
    autos = [p for p in permutations(Z)
             if all(tuple(sorted((p[i],p[j]))) in E for i,j in E)]
    hist, labeled = Counter(), Counter()
    best, example = -2, None
    ordinary = edges + [(j,i) for i,j in edges]
    base = np.zeros(len(U), dtype=np.uint16)
    for e,(i,j) in enumerate(ordinary):
        base |= (((I & bits[i]) != 0) & ((J & bits[j]) != 0)).astype(np.uint16) << e
    for t in Z:
        deg = [sum(j == i for _,j in ordinary) + int(i == t) for i in Z]
        ok = np.all(cols <= np.array([1+d for d in deg], dtype=np.uint8)[:,None], axis=0)
        code = base | (((I & bits[t]) != 0) & ((J & bits[t]) != 0)).astype(np.uint16) << 10
        pools = []
        for c in [0,1,2,4,8,16,1024]:
            sel = ok & (code == c)
            pools.append((need_B[sel], Fcross[sel], mask[sel]))
        for B in Bsets:
            orbit = {(sum(bits[p[i]] for i in Z if B & bits[i]), p[t]) for p in autos}
            if (B,t) != min(orbit):
                continue
            score, P = optimize(B, deg, pools)
            hist[score] += 1
            labeled[score] += len(orbit)
            if score > best:
                best = score
                if P is not None:
                    example = certificate(edges, B, t, P, score)
        print(name, "through t =", t, "representative histogram", dict(sorted(hist.items())),
              "seconds", round(monotonic()-start,1), flush=True)
    assert sum(labeled.values()) == 245
    print("RESULT", name, "automorphisms", len(autos), "representatives", dict(sorted(hist.items())),
          "labeled", dict(sorted(labeled.items())), "best", best, "example", example, flush=True)
```
