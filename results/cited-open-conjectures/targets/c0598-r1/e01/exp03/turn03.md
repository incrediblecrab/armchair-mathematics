```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, islice
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def pinned(a, b):
    if b < 6:
        return b-a in (1, 5)
    return a in (0, 3)

# Compile the P6 cuts involving at most two vertices outside the seven-vertex core.
# A positive sign means the candidate path requires this pair to be absent.
local = [set(), set(), set()]
for k in (0, 1, 2):
    for p in permutations(range(7+k), 6):
        if p[0] > p[-1] or not set(range(7, 7+k)).issubset(p):
            continue
        clause = []
        for i,j in comb(range(6), 2):
            a,b = sorted((p[i], p[j]))
            edge = j == i+1
            if b <= 6:
                if pinned(a,b) != edge:
                    break
            else:
                clause.append((a,b,-1 if edge else 1))
        else:
            local[k].add(tuple(sorted(clause)))
assert not local[0]
print("distinct local one-/two-vertex path cuts per placement:",
      len(local[1]), len(local[2]), flush=True)

def paths(g):
    def visit(p, forbidden):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        v = p[-1]
        for w in bits(g[v] & ~forbidden):
            yield from visit(p+(w,), forbidden | g[v])
    for v in range(len(g)):
        yield from visit((v,), 1 << v)

def game(g):
    n = len(g)
    full = (1 << n)-1
    closed = np.array([m | (1 << i) for i,m in enumerate(g)], dtype=np.uint32)
    nb = [list(bits(int(m))) for m in closed]
    S = full ^ (closed[:,None,None] | closed[None,:,None] | closed[None,None,:])
    # Each lookup returns the union of closed neighborhoods of a byte of robber positions.
    luts = []
    for h in range(0,n,8):
        tab = np.zeros(256, dtype=np.uint32)
        for k in range(1,256):
            v = h+(k & -k).bit_length()-1
            tab[k] = tab[k & (k-1)] | (closed[v] if v < n else np.uint32(0))
        luts.append(tab)
    rounds = 0
    while True:
        P = np.zeros_like(S)
        for i,tab in enumerate(luts):
            P |= tab[(S >> (8*i)) & 255]
        # Universal quantifier over simultaneous cop moves, factored over the three cops.
        for axis in range(3):
            old = P.swapaxes(0,axis)
            new = np.empty_like(old)
            for v in range(n):
                new[v] = np.bitwise_and.reduce(old[nb[v]], axis=0)
            P = new.swapaxes(0,axis)
        N = S & P
        if np.array_equal(N,S):
            return S, rounds
        S = N
        rounds += 1

def search(n, seconds):
    start = monotonic()
    E = [[0]*n for _ in range(n)]
    pairs = list(comb(range(n), 2))
    for k,(a,b) in enumerate(pairs,1):
        E[a][b] = E[b][a] = k
    top = len(pairs)
    def fresh():
        nonlocal top
        top += 1
        return top

    free = list(range(7,n))
    models = cuts = copwins = 0
    depth = Counter()
    best = None
    status = "TIME LIMIT"
    with Glucose4() as sat:
        add = sat.add_clause
        for a,b in comb(range(7),2):
            add([E[a][b] * (1 if pinned(a,b) else -1)])
        for k in (1,2):
            for F in comb(free,k):
                image = tuple(range(7))+F
                for c in local[k]:
                    add([s*E[image[a]][image[b]] for a,b,s in c])
        forbidden = {0, *(1<<h for h in range(6)),
                     *((1<<h) | (1<<((h+1)%6)) for h in range(6))}
        for v in free:
            for m in forbidden:
                add([(-1 if m >> h & 1 else 1)*E[h][v] for h in range(6)])
        # Use h0,h3 as the two least significant bits: the planted opposite
        # pair is the smallest admissible mask, so pinning it first loses nothing.
        for v,w in zip(range(6,n-1), range(7,n)):
            prefix = []
            for h in (5,4,2,1,3,0):
                a,b = E[h][v], E[h][w]
                add(prefix+[-a,b])
                if h != 0:
                    t = fresh()
                    add(prefix+[-a,-b,t])
                    add(prefix+[a,b,t])
                    prefix = [-t]

        for C in comb(range(n),3):
            candidates = []
            for r in range(n):
                if r in C:
                    continue
                need = []
                for v in C:
                    a,b = sorted((r,v))
                    if b <= 6:
                        if pinned(a,b):
                            break
                    else:
                        need.append(-E[a][b])
                else:
                    if not need:  # r always witnesses this triple
                        candidates = None
                        break
                    if len(need) == 1:
                        candidates.append(need[0])
                    else:
                        t = fresh()
                        for lit in need:
                            add([-t,lit])
                        candidates.append(t)
            if candidates is not None:
                add(candidates)

        while monotonic()-start < seconds:
            sat.conf_budget(500)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                status = "EXHAUSTED"
                break
            model = sat.get_model()
            models += 1
            g = [0]*n
            for a,b in pairs:
                if model[E[a][b]-1] > 0:
                    g[a] |= 1<<b
                    g[b] |= 1<<a
            ps = list(islice(paths(g), 160))
            if ps:
                for p in ps:
                    add([(-1 if j == i+1 else 1)*E[p[i]][p[j]]
                         for i,j in comb(range(6),2) if max(p[i],p[j]) > 6])
                cuts += len(ps)
                continue
            assert all((g[a]|g[b]|g[c]|(1<<a)|(1<<b)|(1<<c)) != (1<<n)-1
                       for a,b,c in comb(range(n),3))
            safe, rounds = game(g)
            if np.all(safe != 0):
                assert sum(1 for _ in paths(g)) == 0
                print("HIT n =", n, "adjacency rows, bit 0 = vertex 0:", g)
                print("zero induced P6; safe masks in lexicographic unordered-triple"
                      " order, repetitions included:",
                      [int(safe[c]) for c in cwr(range(n),3)], flush=True)
                status = "HIT"
                break
            copwins += 1
            depth[rounds] += 1
            if best is None or rounds > best[0]:
                best = (rounds,g)
            add([-model[E[a][b]-1] for a,b in pairs if b > 6])
        print("n", n, status, "SAT models", models, "lazy P6 cuts", cuts,
              "P6-free three-cop wins", copwins, "fixed-point depths", dict(depth),
              "example (max depth, adjacency rows)", best,
              "conflicts", sat.accum_stats()["conflicts"],
              "seconds", round(monotonic()-start,1), flush=True)

for order in (20,22,24):
    search(order, 80)
```
