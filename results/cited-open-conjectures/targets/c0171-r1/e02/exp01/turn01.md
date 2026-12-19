```python
from collections import Counter
from functools import cache
from itertools import groupby
from math import isqrt, prod
from shutil import which
from time import monotonic
import signal

B = 1 << 60

@cache
def inv_bounds(d):
    k = isqrt(B * B // d)
    return k, k + int(k * k * d != B * B)

@cache
def q_upper(d, f):
    if d == f:
        return 0
    a, b = inv_bounds(d)
    c, e = inv_bounds(f)
    return max(b - c, e - a) ** 2

def profiles(m, h):
    # A branch vertex has r open branch-to-branch incidences, p pendant
    # threads and a returning threads. Its contribution to 2m is r+2p+2a.
    by_weight = {}
    for w in range(3, 2*m + 1):
        choices = []
        for p in range(w//2 + 1):
            for a in range((w-2*p)//2 + 1):
                r = w - 2*p - 2*a
                if (r == 0) != (h == 1) or w-p < 3:
                    continue
                choices.append((w, r, p, a))
        by_weight[w] = sorted(choices)

    def visit(left, k, previous, prefix):
        weights = (left,) if k == 1 else range(previous[0], left//k + 1)
        for w in weights:
            for x in by_weight.get(w, ()):
                if x < previous:
                    continue
                P = prefix + (x,)
                if k > 1:
                    yield from visit(left-w, k-1, x, P)
                else:
                    rs = [v[1] for v in P]
                    if sum(rs) >= 2*(h-1) and 2*max(rs) <= sum(rs):
                        yield P
    yield from visit(2*m, h, (3, -1, -1, -1), ())

def core_matrices(P):
    h = len(P)
    A = [[0]*h for _ in P]
    rem = [v[1] for v in P]
    initial = tuple(tuple(g) for _, g in groupby(range(h), key=P.__getitem__))

    def connected():
        seen = {0}
        stack = [0]
        while stack:
            for j, x in enumerate(A[stack.pop()]):
                if x and j not in seen:
                    seen.add(j)
                    stack.append(j)
        return len(seen) == h

    # Lexicographically greatest upper triangle under profile-preserving
    # relabelings. Once a row is fixed, each tied cell splits by that row.
    def better(cells, i):
        if i >= h-1:
            return False
        target = tuple(A[i][i+1:])
        for v in cells[0]:
            nxt = []
            row = []
            for cell in cells:
                ordered = sorted((j for j in cell if j != v),
                                 key=A[v].__getitem__, reverse=True)
                for x, g in groupby(ordered, key=A[v].__getitem__):
                    block = tuple(g)
                    nxt.append(block)
                    row.extend([x]*len(block))
            row = tuple(row)
            if row > target or (row == target and better(nxt, i+1)):
                return True
        return False

    def rows(i):
        s = sum(rem[i:])
        if 2*max(rem[i:]) > s:
            return
        if i == h-1:
            if rem[i] == 0 and connected() and not better(initial, 0):
                yield tuple(tuple(row) for row in A)
            return
        tied = [False]*h
        for j in range(i+2, h):
            tied[j] = (P[j] == P[j-1] and
                       all(A[k][j] == A[k][j-1] for k in range(i)))
        cap = [0]*(h+1)
        for j in range(h-1, i, -1):
            cap[j] = cap[j+1] + rem[j]

        def fill(j, need):
            if j == h:
                if need == 0:
                    yield from rows(i+1)
                return
            hi = min(need, rem[j])
            if tied[j]:
                hi = min(hi, A[i][j-1])
            for x in range(max(0, need-cap[j+1]), hi+1):
                A[i][j] = A[j][i] = x
                rem[j] -= x
                yield from fill(j+1, need-x)
                rem[j] += x
        yield from fill(i+1, rem[i])
    yield from rows(0)

def stop(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM, stop)
signal.alarm(265)
start = monotonic()
last = 1
print("One-edge core: paths only. Reduced P2 is excluded but has equality;"
      " P3 has R=sqrt(2)>1; P4 is excluded.", flush=True)
print("Optional local enumerators:",
      {x: which(x) for x in ("geng", "nauty-geng", "multig", "nauty-multig")
       if which(x)}, flush=True)
print("m | nonisomorphic irregular cores | single-edge masks | reduced choices"
      " | certified minimum leaf slack (millionths, rounded down)", flush=True)

try:
    for m in range(2, 19):
        counts = Counter()
        minimum = None
        for h in range(1, 2*m//3 + 1):
            for P in profiles(m, h):
                leaves = sum(p for _, _, p, _ in P)
                delta = max(w-p for w, _, p, _ in P)
                # In every shortest realization a spanning tree can preserve
                # the entire star at a maximum-degree vertex. Every tree
                # also has all original pendant endpoints as leaves.
                L = max(delta, leaves)
                # Splitting a leaf--hub edge cannot increase Q; splitting
                # a hub--hub edge cannot decrease it. This upper bound
                # therefore applies simultaneously to every single-edge mask.
                U = sum(p*q_upper(w-p, 1) + (w-2*p)*q_upper(w-p, 2)
                        for w, _, p, _ in P)
                slack = (L-2)*B*B - U
                for A in core_matrices(P):
                    if slack < 0:
                        print("FIRST MASK GROUP REQUIRING A FINER FILTER",
                              "m =", m, "profile =", P, "matrix =", A,
                              "previously exhausted through", last, flush=True)
                        raise StopIteration
                    bundles = [A[i][j] for i in range(h)
                               for j in range(i+1, h) if A[i][j]]
                    counts["cores"] += 1
                    counts["masks"] += 1 << (leaves + len(bundles))
                    counts["choices"] += (3**leaves *
                                          prod(2*k+1 for k in bundles) *
                                          prod(a+1 for _, _, _, a in P))
                    minimum = slack if minimum is None else min(minimum, slack)
        last = m
        print(m, counts["cores"], counts["masks"], counts["choices"],
              minimum*10**6//(B*B), flush=True)
except TimeoutError:
    print("Time cutoff; partial layer not counted.", flush=True)
except StopIteration:
    pass
finally:
    signal.alarm(0)
    print("FULLY EXHAUSTED THROUGH", last, "elapsed", round(monotonic()-start, 2),
          flush=True)
```
