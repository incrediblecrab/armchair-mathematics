```python
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb
from scipy.optimize import linprog

def binary_flats(cols):
    result = {}
    for mask in range(1 << len(cols)):
        span = {0}
        for i, v in enumerate(cols):
            if mask >> i & 1:
                span |= {w ^ v for w in span}
        closed = sum(1 << i for i, v in enumerate(cols) if v in span)
        result[closed] = len(span).bit_length() - 1
    return result

K = binary_flats([i ^ j for i, j in combinations([0, 1, 2, 4], 2)])
F = binary_flats(list(range(1, 8)))
rank, orbit = {}, {}
for k, rk in K.items():
    for f, rf in F.items():
        for u in range(4):
            x = k | (f << 6) | (u << 13)
            rank[x] = rk + rf + u.bit_count()
            orbit[x] = (k.bit_count(), rf, u.bit_count())
levels = [sorted(x for x in rank if rank[x] == r) for r in range(9)]
Y = levels[5]
H = levels[6] + levels[7]
E, = levels[8]
assert (len(levels[6]), len(levels[7])) == (91, 16)
print("D-flat rank counts:", list(map(len, levels)))

ends = {}
def prefixes(x):
    v = [1] + [0]*15
    for y, row in ends.items():
        if y & x == y:
            for s, n in row.items():
                v[s] += n
    return v

for r in range(1, 5):
    for x in levels[r]:
        ends[x] = {s | (1 << (r-1)): n for s, n in enumerate(prefixes(x)) if n}
pre = {x: prefixes(x) for x in Y + H}
inside = [[y for y in Y if y & h == y] for h in H]
def gamma(flags):
    beta = flags.copy()
    for bit in (1, 2, 4, 8, 16):
        for s in range(32):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    v = [0]*3
    for s in range(16):
        if not (s & (s << 1)):
            v[s.bit_count()] += beta[31 ^ s]
    return tuple(v)

base = gamma(prefixes(E) + [sum(pre[y][s] for y in Y) for s in range(16)])
delta = [gamma([0]*16 + [pre[h][s] - sum(pre[y][s] for y in ys) for s in range(16)])
         for h, ys in zip(H, inside)]
def hpoly(g):
    a,b,c = g
    v = (a, 5*a+b, 10*a+3*b+c)
    return v + v[::-1]
print("empty gamma, H* ascending:", base, hpoly(base))

hg, yg = defaultdict(list), defaultdict(list)
for i,h in enumerate(H):
    hg[orbit[h]].append(i)
for y in Y:
    yg[orbit[y]].append(y)
ht, yt = sorted(hg), sorted(yg)
print("block type (#graphic edges,Fano rank,#free), multiplicity, #contained Y, delta:")
for o in ht:
    i = hg[o][0]
    assert all(delta[j] == delta[i] and len(inside[j]) == len(inside[i]) for j in hg[o])
    print(o, len(hg[o]), len(inside[i]), delta[i])

n = len(H)
after = [sum(1 << j for j in range(i+1, n) if rank[h & H[j]] <= 4)
         for i,h in enumerate(H)]
counts, lo, hi, arglo = [0]*5, [None]*5, [None]*5, [None]*5
def search(path, allowed, a,b,c):
    k = len(path)
    d = b*b-4*a*c
    counts[k] += 1
    if lo[k] is None or d < lo[k]:
        lo[k], arglo[k] = d, (path, (a,b,c))
    if hi[k] is None or d > hi[k]:
        hi[k] = d
    if k < 4:
        while allowed:
            bit = allowed & -allowed
            allowed ^= bit
            i = bit.bit_length()-1
            da,db,dc = delta[i]
            search(path+(i,), allowed & after[i], a+da,b+db,c+dc)
search((), (1 << n)-1, *base)
for k in range(5):
    path,g = arglo[k]
    print("k, count, Dmin, Dmax, minimizing blocks (masks), gamma:",
          k, counts[k], lo[k], hi[k], [H[i] for i in path], g)

def check_augmented(path, expected):
    hypers = [H[i] for i in path] + [y for y in Y if not any(y & H[i] == y for i in path)]
    rows = [(0, 0, (1,))]
    for r, layer in enumerate(levels[1:5] + [hypers, [E]], 1):
        more = []
        for x in layer:
            p = [0]*(r+1)
            for y, ry, fy in rows:
                if x & y != y:
                    continue
                q = r-ry
                sign = 1 if q % 2 else -1
                for j, v in enumerate(fy):
                    for l in range(q+1):
                        p[j+l] += sign*v
            more.append((x, r, p))
        rows.extend(more)
    actual = [0]*7
    for y, ry, fy in rows:
        q = 6-ry
        for j,v in enumerate(fy):
            actual[q+j] += (-1)**q * v
    assert tuple(actual) == hpoly(expected)+(0,), (path, actual, expected)
for path,g in arglo:
    check_augmented(path,g)
for o in ht:
    i = hg[o][0]
    check_augmented((i,), tuple(x+y for x,y in zip(base,delta[i])))
print("Independent 4.6-4.7 polynomial checks passed.")

A = [[sum(y & H[j] == y for j in hg[o]) for o in ht] for t in yt for y in yg[t][:1]]
for row,t in zip(A,yt):
    for y in yg[t]:
        assert row == [sum(y & H[j] == y for j in hg[o]) for o in ht]
def dot(v,w):
    return sum(a*b for a,b in zip(v,w))
def lp(label, weights, divisor):
    # z is the weight per individual block, constant within each block orbit.
    gains = [dot(weights, di) for di in delta]
    f = [len(hg[o])*gains[hg[o][0]] for o in ht]
    opt = linprog([-v for v in f], A_ub=A, b_ub=[1]*len(A), bounds=(0,None), method="highs")
    assert opt.success, opt.message
    rational = lambda v: Q(float(v)).limit_denominator(1000000)
    z = [rational(v) for v in opt.x]
    w = [rational(-v) for v in opt.ineqlin.marginals]
    assert min(z+w) >= 0 and all(dot(row,z) <= 1 for row in A)
    assert all(dot(col,w) >= v for col,v in zip(zip(*A),f))
    assert dot(f,z) == sum(w)
    start = dot(base,weights)
    exact = Q(start+sum(w),divisor)
    uniform = max([Q(0)] + [Q(v,len(ys)) for v,ys in zip(gains,inside)])
    print(label, "exact maximum:", exact, "uniform per-Y weight:", uniform/divisor,
          "uniform upper bound:", (start+len(Y)*uniform)/divisor)
    print("  nonzero dual weights per Y:", [(t,str(v/(len(yg[t])*divisor))) for t,v in zip(yt,w) if v])
for q in (4,2,1):
    lp("G(-1/%d)"%q, (q*q,-q,1), q*q)
for i,name in enumerate(("a","b","c")):
    lp("-"+name, tuple(-int(j==i) for j in range(3)), 1)
```
