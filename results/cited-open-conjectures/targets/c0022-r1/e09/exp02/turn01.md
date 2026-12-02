```python
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
import sympy as sp

# Nodes 0--1==2--3: long roots first, with parameters (q,q,q^2,q^2).
S = tuple(range(4))
C = ((2,-1,0,0), (-1,2,-1,0), (0,-2,2,-1), (0,0,-1,2))
I = tuple(tuple(int(i == j) for i in S) for j in S)

def reflect_right(g, s):
    return tuple(tuple(g[j][i] - C[s][j]*g[s][i] for i in S) for j in S)

elts, index, word, right = [I], {I: 0}, [()], []
for u, g in enumerate(elts):
    row = []
    for s in S:
        h = reflect_right(g, s)
        if h not in index:
            index[h] = len(elts)
            elts.append(h)
            word.append(word[u] + (s,))
        row.append(index[h])
    right.append(row)

N = len(elts)
length = list(map(len, word))
assert (N, max(length)) == (1152, 24)
def follow(w):
    t = 0
    for s in w:
        t = right[t][s]
    return t

inv = [follow(reversed(w)) for w in word]
left = [[inv[right[inv[t]][s]] for s in S] for t in range(N)]

def double_cosets(J):
    orb, blocks = [-1]*N, []
    for r in range(N):  # BFS enumeration makes r a minimum-length representative.
        if orb[r] != -1:
            continue
        a = len(blocks)
        block = [r]
        orb[r] = a
        for t in block:
            for s in J:
                for v in (left[t][s], right[t][s]):
                    if orb[v] == -1:
                        orb[v] = a
                        block.append(v)
        blocks.append(block)
    return orb, blocks

def neighbors(r, steps, orb, rank, par):
    # From one chamber above the target flag, enumerate the unique closest
    # chamber in every neighboring flag using the minimal reps of R/W_J.
    out = [0]*rank
    for w in steps:
        v = {r: 1}
        for s in w:
            new = defaultdict(int)
            p = par[s]
            for t, n in v.items():
                u = right[t][s]
                if length[u] > length[t]:
                    new[u] += p*n
                else:
                    new[u] += n
                    new[t] += (p-1)*n
            v = new
        for t, n in v.items():
            out[orb[t]] += n
    return out

def layers(M):
    lev = [-1]*len(M)
    lev[0] = 0
    queue = [0]
    for t in queue:
        for u, n in enumerate(M[t]):
            if n and lev[u] < 0:
                lev[u] = lev[t]+1
                queue.append(u)
    return lev

def spectrum_test(b, a, c):
    x = sp.Symbol("x")
    P = lambda e: sp.Poly(e, x, domain=sp.QQ)
    d = len(a)-1
    prev, F = P(1), P(x-a[0])
    for h in range(1, d+1):
        prev, F = F, P(x-a[h])*F - b[h-1]*c[h]*prev
    eps = sp.Rational(1, 16)
    while True:
        rr = F.intervals(eps=eps)
        assert len(rr) == d+1 and all(m == 1 for _, m in rr)
        (lo, hi), _ = rr[-2]
        if lo == hi or F.eval(lo)*F.eval(hi) != 0:
            break
        eps /= 16
    if lo == hi:
        f = P(x-lo)
    else:
        f, = [g for g, _ in F.factor_list()[1] if g.count_roots(lo, hi)]
    u = [P(1), P(x)/1 if False else P(x/sp.Integer(b[0])).rem(f)]
    for h in range(1, d):
        u.append(((P(x-a[h])*u[h]-c[h]*u[h-1]).mul_ground(
            sp.Rational(1,b[h]))).rem(f))
    assert ((P(x-a[d])*u[d]-c[d]*u[d-1]).rem(f)).is_zero

    def sign(p):
        if p.is_zero:
            return 0
        if p.degree() == 0:
            return int(sp.sign(p.LC()))
        l, r = lo, hi
        while True:
            if p.eval(l)*p.eval(r) > 0 and not p.count_roots(l, r):
                return int(sp.sign(p.eval(l)))
            l, r = f.refine_root(l, r, steps=4)

    print("  theta1 polynomial, interval:", f.as_expr(), (lo, hi))
    for i in range(d//2+1, d-1):
        ds = [(i*i*(P(1)-u[j])-j*j*(P(1)-u[i])).rem(f) for j in (d-1,d)]
        signs = tuple(sign(p) for p in ds)
        print("  i, exact D pair (evaluated at theta1), signs:",
              i, tuple(p.as_expr() for p in ds), signs,
              "WIN" if signs == (1,1) else "loss")

for q in (2, 3):
    par = (q,q,q*q,q*q)
    weight = [prod(par[s] for s in w) for w in word]
    assert max(weight) == q**36
    total, bad_diam, good_diam = Counter(), Counter(), Counter()
    witness = None
    for m in (1,2):
        for omitted in combinations(S, m):
            J = tuple(s for s in S if s not in omitted)
            orb, blocks = double_cosets(J)
            reps = [B[0] for B in blocks]
            rank = len(reps)
            den = sum(weight[t] for t in blocks[0])
            masses = [sum(weight[t] for t in B) for B in blocks]
            assert all(n % den == 0 for n in masses)
            sizes = [n//den for n in masses]
            stats = Counter()
            for a in range(1, rank):
                r = reps[a]
                ai = orb[inv[r]]
                if length[r] > 3 or ai < a:
                    continue
                move = sorted({a, ai})
                steps = [word[t] for h in move for t in blocks[h]
                         if all(length[right[t][s]] > length[t] for s in J)]
                M = [neighbors(t, steps, orb, rank, par) for t in reps]
                k = sum(sizes[h] for h in move)
                assert all(sum(row) == k for row in M)
                assert M[0] == [sizes[h] if h in move else 0 for h in range(rank)]
                assert all(sizes[t]*M[t][v] == sizes[v]*M[v][t]
                           for t in range(rank) for v in range(t))
                lev = layers(M)
                if -1 in lev:
                    stats["disconnected"] += 1
                    continue
                d = max(lev)
                profiles = {}
                mismatch = None
                for t, h in enumerate(lev):
                    counts = [0,0,0]
                    for v,n in enumerate(M[t]):
                        if n:
                            delta = lev[v]-h
                            assert -1 <= delta <= 1
                            counts[1+delta] += n
                    counts = tuple(counts)
                    if h in profiles and profiles[h][1] != counts:
                        mismatch = (h, word[reps[profiles[h][0]]], profiles[h][1],
                                    word[reps[t]], counts)
                        break
                    profiles[h] = t, counts
                if mismatch:
                    stats["not_DR"] += 1
                    bad_diam[d] += 1
                    if witness is None or d > witness[0]:
                        witness = (d, omitted, word[r], mismatch)
                    continue
                stats["DR"] += 1
                good_diam[d] += 1
                c, diag, b = map(list, zip(*(profiles[h][1] for h in range(d+1))))
                print("DR q, omitted, w, d, array:", q, omitted, word[r], d,
                      (b[:-1], c[1:]))
                if d >= 5:
                    spectrum_test(b, diag, c)
            total.update(stats)
            print("q, omitted, orbital rank, outcomes:", q, omitted, rank, dict(stats))
    print("TOTAL", q, dict(total), "non-DR diameters", sorted(bad_diam.items()),
          "DR diameters", sorted(good_diam.items()))
    print("max-diameter rejection witness (d, omitted, w, (layer, t, counts, t', counts')):",
          witness)
```
