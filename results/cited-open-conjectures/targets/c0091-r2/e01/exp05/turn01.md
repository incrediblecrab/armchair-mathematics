```python
from itertools import product
from functools import lru_cache
from math import perm

seed = (4, 6, 4, -6, -4, 6, -4, -6)
spans = (4, -4, 6, -6)
assert all(seed[(i+s) % len(seed)] == -s for i, s in enumerate(seed))

def experiment(k):
    W = [w for w in product(range(k), repeat=7)
         if all(a != b for a, b in zip(w, w[1:]))]
    idx = {w: i for i, w in enumerate(W)}
    reps = [i for i, w in enumerate(W)
            if list(dict.fromkeys(w)) == list(range(len(set(w))))]

    # At arrival j the eight available positions are j-7,...,j.
    # A test is (centre, left cycle neighbour, right cycle neighbour, chord).
    def schedule(d, universal=False):
        ans = []
        for j in range(len(d)):
            tests = []
            for s in spans:
                v = j - max(1, s)
                if universal or d[v % len(d)] == s:
                    h = 7 + v - j
                    tests.append((h, h-1, h+1, h+s))
            ans.append(tuple(tests))
        return ans

    @lru_cache(None)
    def incoming(tests):
        pred = [[] for _ in W]
        for i, w in enumerate(W):
            for x in range(k):
                if x == w[-1]:
                    continue
                z = w + (x,)
                if all(z[a] not in (z[b], z[c], z[e]) and
                       len({z[b], z[c], z[e]}) == 2 for a,b,c,e in tests):
                    pred[idx[z[1:]]].append(i)
        return pred

    def run(d, r, universal=False):
        phase = [incoming(t) for t in schedule(d, universal)]
        n = len(d)*r
        bits = [0]*len(W)
        for b, i in enumerate(reps):
            bits[i] = 1 << b
        hist = [bits]
        for j in range(n):
            new = []
            for ps in phase[j % len(d)]:
                u = 0
                for i in ps:
                    u |= bits[i]
                new.append(u)
            bits = new
            hist.append(bits)
        closed = [(b,i) for b,i in enumerate(reps) if (bits[i] >> b) & 1]
        diag = sum(perm(k, len(set(W[i]))) for _,i in closed)
        out = dict(k=k, N=n, universal=universal, diagonal_support=diag,
                   canonical_diagonal_support=len(closed))
        if closed:
            b, i = closed[0]
            root, flag, col = i, 1 << b, []
            for j in reversed(range(n)):
                col.append(W[i][-1])
                i = next(q for q in phase[j % len(d)][i] if hist[j][q] & flag)
            assert i == root
            col.reverse()
            for v in range(n):
                for s in (spans if universal else (d[v % len(d)],)):
                    C = {col[(v-1)%n], col[(v+1)%n], col[(v+s)%n]}
                    assert len(C) == 2 and col[v] not in C
            out["witness"] = "".join(map(str, col))
        print(out, flush=True)

    run(seed, 5)
    if k == 4:
        # A witness satisfying every possible local span would work for
        # every matching at this N, and tile every multiple of N.
        for n in (20, 40, 60):
            run((4,), n, universal=True)

for k in (3, 4):
    experiment(k)
```
