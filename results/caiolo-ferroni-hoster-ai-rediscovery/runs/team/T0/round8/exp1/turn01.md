```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from scipy.optimize import linprog

edges = list(combinations(range(4), 2))
graphic = {}
for p in product(range(4), repeat=4):
    mask = sum(1 << i for i, (u, v) in enumerate(edges) if p[u] == p[v])
    graphic[mask] = 4 - len(set(p))
assert Counter(graphic.values()) == {0: 1, 1: 6, 2: 7, 3: 1}

def line(n):
    return [(0, 0), *[(1 << i, 1) for i in range(n)], ((1 << n) - 1, 2)]

def experiment(a, b):
    levels = [[] for _ in range(8)]
    typ = {}
    for (u, i), (v, j), (w, k) in product(line(a), line(b), graphic.items()):
        X = u | (v << a) | (w << (a + b))
        levels[i + j + k].append(X)
        typ[X] = (i, j, w.bit_count())  # graphic edge counts 2 and 3 distinguish matching and triangle
    K = levels[4]
    blocks = levels[5] + levels[6]
    E, = levels[7]
    @cache
    def flags(X, S):
        if not S:
            return 1
        r = S.bit_length()
        return sum(flags(Y, S ^ (1 << (r-1))) for Y in levels[r] if Y & X == Y)
    def phi(X):
        f = [flags(X, S) for S in range(8)]
        for bit in (1, 2, 4):
            for S in range(8):
                if S & bit:
                    f[S] -= f[S ^ bit]
        return (f[7], f[6] + f[5] + f[3], f[2])

    local = {X: phi(X) for X in K + blocks + [E]}
    base = tuple(sum(local[Y][i] for Y in K) - local[E][i] for i in range(3))
    kt = sorted({typ[Y] for Y in K})
    bt = sorted({typ[H] for H in blocks})
    mult = [sum(typ[Y] == t for Y in K) for t in kt]
    orbit = {}
    for H in blocks:
        inside = [Y for Y in K if H & Y == Y]
        counts = Counter(typ[Y] for Y in inside)
        row = tuple(counts[t] for t in kt)
        delta = tuple(local[H][i] - sum(local[Y][i] for Y in inside) for i in range(3))
        value = row, delta
        assert orbit.setdefault(typ[H], value) == value
    rows, ds = zip(*(orbit[t] for t in bt))
    print("\nPARENT", (a,b), "rank counts", list(map(len, levels)), "G0", base)
    print("block type (line ranks, graphic edge count): (multiplicity, absorbed, delta)")
    print({t: (sum(typ[H] == t for H in blocks), sum(row), d) for t,row,d in zip(bt,rows,ds)})

    def dot(u,v):
        return sum(i*j for i,j in zip(u,v))
    def certify(label, obj):
        gain = [dot(obj,d) for d in ds]
        start = dot(obj,base)
        uniform = max([Q(0)] + [Q(g, sum(r)) for r,g in zip(rows,gain)])
        lp = linprog(mult, A_ub=[[-i for i in row] for row in rows],
                     b_ub=[-g for g in gain], bounds=(0,None), method="highs")
        assert lp.success, lp.message
        y = [max(Q(0), Q(float(z)).limit_denominator(10**5)) for z in lp.x]
        repair = max([Q(0)] + [(g-dot(row,y))/sum(row) for row,g in zip(rows,gain)])
        y = [z+repair for z in y]
        assert all(z >= 0 for z in y) and all(dot(row,y) >= g for row,g in zip(rows,gain))
        bound = start + dot(mult,y)
        print(label, "base", start, "delta range", (min(gain),max(gain)),
              "uniform y", str(uniform), "uniform bound", str(start+len(K)*uniform),
              "verified upper bound", str(bound),
              "nonzero y by K type", {t:str(z) for t,z in zip(kt,y) if z})
        return bound

    cut1 = certify("G(-2)", (1,-2,4))
    cut2 = certify("16G(-1/4)", (16,-4,1))
    certify("-A", (-1,0,0))
    certify("-C", (0,0,-1))
    excluded = min(cut1,cut2) <= 0
    print("initial strict cuts infeasible:", excluded)
    return excluded

for sizes in [(3,4), (3,5), (4,5)]:
    if not experiment(*sizes):
        break
```
