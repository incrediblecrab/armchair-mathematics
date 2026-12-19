```python
from itertools import combinations
from collections import deque
from time import monotonic
import numpy as np
from pysat.solvers import Solver

n = 21
pairs = list(combinations(range(n), 2))
m = len(pairs)
ALL = (1 << (m+1)) - 2
E = np.zeros((n,n), dtype=np.int16)
for e,(i,j) in enumerate(pairs,1):
    E[i,j] = E[j,i] = e
S = np.array(list(combinations(range(n),7)), dtype=np.int16)
Q = np.array(list(combinations(range(n),4)), dtype=np.int16)
p = np.array([0,6,1,5,2,4,3])
P = np.concatenate([E[S[:,o[:-1]],S[:,o[1:]]] for o in (p,6-p)])
K = np.stack([E[Q[:,i],Q[:,j]] for i,j in combinations(range(4),2)], axis=1)
C = E[Q,Q[:,[1,2,3,0]]]

def mask(ids):
    b = 0
    for e in ids:
        b |= 1 << int(e)
    return b

def arr(b):
    return np.array([bool((b >> e) & 1) for e in range(m+1)])

def lex(b):
    return ''.join('1' if x else '0' for x in arr(b)[1:])

def independent(b):
    blue = {ij for e,ij in enumerate(pairs,1) if b & (1 << e)}
    def isblue(i,j):
        return (min(i,j),max(i,j)) in blue
    red = [0,0]
    for s in combinations(range(n),7):
        for h,o in enumerate(((0,6,1,5,2,4,3),(6,0,5,1,4,2,3))):
            w = tuple(s[i] for i in o)
            red[h] += not any(isblue(i,j) for i,j in zip(w,w[1:]))
    cycles = sum(isblue(i,j) and isblue(j,k) and isblue(k,l) and isblue(i,l)
                 for i,j,k,l in combinations(range(n),4))
    return (*red, cycles)

seeds = [
    '000000110111001111110000000100011111111110101011111010011010111111001111011011111100111101100011111010011111111001111010100011101111100011101110111110100100011101110011101110111011100101101100101100001100000000',
    '000000001111111111110001111001000011111001111001111101101000001111111111111111001111101101000110111111011001101111110110110111111011110111111011000000101110111101001111101001000101100010110010110101100000100000'
]

# Find edges certified never to change along any sequence of one-edge moves
# through valid clique-avoidance seeds. A blue edge needs five fixed reds
# on a path; a red edge needs five fixed blues in a K4.
def frozen(b):
    B = arr(b)
    blue, red = B.copy(), ~B
    red[0] = False
    while True:
        r = red[P]
        use = (r.sum(axis=1) == 5)
        ids = P[use][~r[use]]
        nb = np.zeros_like(B)
        nb[ids[B[ids]]] = True
        a = blue[K]
        use = (a.sum(axis=1) == 5)
        ids = K[use][~a[use]]
        nr = np.zeros_like(B)
        nr[ids[~B[ids]]] = True
        assert not (nb & ~blue).any() and not (nr & ~red).any()
        if np.array_equal(nb,blue) and np.array_equal(nr,red):
            return blue,red
        blue,red = nb,nr

class Cutoff(Exception):
    pass

# Yield every inclusion-minimal subset of b hitting all given rows.
# The same operation on original red edges with K4 rows enumerates the
# complements of all inclusion-maximal blue K4-free supergraphs.
def minimal(b, rows, end):
    selected = arr(b)[rows]
    cnt = selected.sum(axis=1)
    assert cnt.min() >= 1
    singles = (cnt == 1)
    forced = np.unique(rows[singles][selected[singles]])
    f = mask(forced)
    residual = ~arr(f)[rows].any(axis=1)
    if not residual.any():
        yield f
        return
    opts = np.sort(np.where(selected[residual],rows[residual],0),axis=1)
    clauses = [tuple(int(e) for e in row if e) for row in np.unique(opts,axis=0)]
    with Solver(name='g4', bootstrap_with=clauses) as sol:
        while sol.solve():
            if monotonic() >= end:
                raise Cutoff
            chosen = {e for e in sol.get_model() if e > 0}
            for e in sorted(chosen):
                chosen.remove(e)
                if any(not any(v in chosen for v in c) for c in clauses):
                    chosen.add(e)
            sol.add_clause([-e for e in chosen])
            yield f | mask(chosen)

# Explore the reconfiguration component of each regenerated K21 seed.
# Every seed in an interval [minimal red-path hitter, maximal K4-free
# supergraph] is valid. These intervals reach every single-edge move:
# adjacent valid seeds have a common maximal supergraph and a common
# minimal subgraph. A successful thinning still lies in this component.
for idx,text in enumerate(seeds,1):
    assert len(text) == m
    b = mask(e for e,c in enumerate(text,1) if c=='1')
    start = monotonic()
    stop = start + (100 if idx == 1 else 145)
    fb,fr = frozen(b)
    fc = fb[C].all(axis=1)
    print("seed",idx,"frozen blue/red, permanent cycles:",
          int(fb.sum()),int(fr.sum()),int(fc.sum()),flush=True)
    if fc.any():
        q = int(np.flatnonzero(fc)[0])
        print("frozen obstruction:",Q[q].tolist())
        for edge in C[q]:
            t = int(np.flatnonzero((fr[P].sum(axis=1)==5) & (P==edge).any(axis=1))[0])
            h,s = divmod(t,len(S))
            print(" edge",pairs[edge-1],"path",S[s,p if h==0 else 6-p].tolist())
    highs,lows = set(),set()
    queue = deque()
    best = None
    best_seed_only = None
    seed_minima = 0
    complete = True
    def inspect(lo):
        global best
        if lo not in lows:
            lows.add(lo)
            a = arr(lo)
            cy = int(a[C].all(axis=1).sum())
            if best is None or cy < best[0]:
                best = (cy,lo)
            if cy == 0:
                chk = independent(lo)
                print("COUNTEREXAMPLE:",lex(lo),"independent:",chk,flush=True)
                assert chk == (0,0,0)
                raise SystemExit
            queue.append((False,lo))
        return int(arr(lo)[C].all(axis=1).sum())
    try:
        for lo in minimal(b,P,stop):
            cy = inspect(lo)
            seed_minima += 1
            if best_seed_only is None or cy < best_seed_only:
                best_seed_only = cy
        print("seed",idx,"minimal thinnings, exact minimum cycles:",
              seed_minima,best_seed_only,flush=True)
        while queue:
            if monotonic() >= stop:
                raise Cutoff
            high,x = queue.popleft()
            if high:
                for lo in minimal(x,P,stop):
                    inspect(lo)
            else:
                for r in minimal(ALL^x,K,stop):
                    hi = ALL^r
                    if hi not in highs:
                        highs.add(hi)
                        queue.append((True,hi))
    except Cutoff:
        complete = False
    print("component",idx,"exhausted:",complete,"maximal seeds:",len(highs),
          "minimal seeds:",len(lows),"pending:",len(queue),"elapsed:",round(monotonic()-start,1))
    if best is not None:
        print("best observed (blue, cycle), bits:",best[1].bit_count(),best[0],lex(best[1]))
        print("direct recount:",independent(best[1]),flush=True)
```
