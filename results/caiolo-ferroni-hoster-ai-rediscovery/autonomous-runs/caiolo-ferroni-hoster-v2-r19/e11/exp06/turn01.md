```python
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb
import numpy as np
import sympy as sp

z = sp.Symbol("z")

def leg_counts(mask, k):
    return tuple(Counter((mask >> (2*i)) & 3 for i in range(k))[j]
                 for j in range(4))

def side(n, key, span):
    full = (1 << n) - 1
    ids, reps, orbit = {}, [], []
    for m in range(full + 1):
        key_m = key(m)
        if key_m not in ids:
            ids[key_m] = len(reps)
            reps.append(m)
        orbit.append(ids[key_m])
    N = len(reps)
    sup = np.zeros((N, N), dtype=int)
    child = []
    for i, m in enumerate(reps):
        free = full ^ m
        child.append({orbit[m | (1 << j)] for j in range(n) if free >> j & 1})
        t = free
        while True:
            sup[i, orbit[m | t]] += 1
            if not t:
                break
            t = (t - 1) & free
    assert list(sup[0]) == [Counter(orbit)[i] for i in range(N)]
    return reps, list(map(span, reps)), sup, child

# Boundary lines 0,...,6 mean <b*u+h>; line 7 means <u>.
def seven_side(k):
    def span(m):
        empty, plain, shifted, double = leg_counts(m, k)
        d = k - empty + int(double > 0)
        if double:
            trace = 255 if not empty else 1 << 7
        else:
            trace = 0 if empty else 1 << (shifted % 7)
        return d, trace
    return side(2*k, lambda m: leg_counts(m, k), span)

def binary_side(cols, key):
    def span(m):
        basis = {}
        def reduce(v):
            for i in sorted(basis, reverse=True):
                if v >> i & 1:
                    v ^= basis[i]
            return v
        for j, v in enumerate(cols):
            if m >> j & 1:
                v = reduce(v)
                if v:
                    basis[v.bit_length()-1] = v
        trace = sum(1 << (a-1) for a in (1, 2, 3) if reduce(a) == 0)
        return len(basis), trace
    return side(len(cols), key, span)

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm_data(g):
    P = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    F = P.sqf_part()
    seq = F.sturm()
    sgn = lambda x: int(sp.sign(x))
    return (P.degree(), F.degree(),
            variations([sgn(p.LC()) * (-1)**p.degree() for p in seq]),
            variations([sgn(p.eval(0)) for p in seq]),
            variations([sgn(p.LC()) for p in seq]))

def edges(sup, keep):
    a = sup[np.ix_(keep, keep)]
    return [[(int(j), int(a[i, j])) for j in np.flatnonzero(a[i]) if j != i]
            for i in range(len(keep))]

def sup_sum(a, es):
    out = a.copy()
    for i, row in enumerate(es):
        for j, w in row:
            out[i] += a[j] if w == 1 else w * a[j]
    return out

results = []

def test(name, L, R, perm, trans=False):
    lm, ls, la, lc = L
    rm, rs, ra, rc = R
    plane = (1 << len(perm)) - 1
    ls = [(d, sum(1 << perm[i] for i in range(len(perm)) if t >> i & 1))
          for d, t in ls]
    def rank(left, right):
        d, t = left
        e, s = right
        inter = t & s
        return d + e - (2 if inter == plane else int(bool(inter)))
    ranks = np.array([[rank(a,b) for b in rs] for a in ls], dtype=int)
    r = int(ranks[-1, -1])
    assert r == 9
    if trans:
        hist = Counter()
        for i, a in enumerate(lm):
            if leg_counts(a,4)[0] or leg_counts(a,4)[3]:
                continue
            for j, b in enumerate(rm):
                if not leg_counts(b,5)[0] and not leg_counts(b,5)[3]:
                    hist[int(ranks[i,j])] += int(la[0,i] * ra[0,j])
        assert sum(hist.values()) == 512
        if name in ("identity", "g0"):
            assert hist[8] == {"identity":126, "g0":64}[name]
    else:
        hist = None

    # Independent constant term: signed spanning-subset sum.
    mu = sum(int(la[0,i] * ra[0,j]) * (-1)**(lm[i].bit_count()+rm[j].bit_count())
             for i,j in zip(*np.where(ranks == r)))
    flat = np.ones(ranks.shape, dtype=bool)
    for i, children in enumerate(lc):
        for ii in children:
            flat[i,:] &= ranks[ii,:] > ranks[i,:]
    for j, children in enumerate(rc):
        for jj in children:
            flat[:,j] &= ranks[:,jj] > ranks[:,j]
    nl = np.flatnonzero(flat.any(axis=1))
    nr = np.flatnonzero(flat.any(axis=0))
    left, right = edges(la, nl), edges(ra, nr)
    ix = np.ix_(nl, nr)
    ranks, flat = ranks[ix], flat[ix]
    level = [flat & (ranks == p) for p in range(r+1)]

    # Q H* = R on [F,top], with Q_j=(-1)^j[1+x+...+x^j], R_j=(-x)^j.
    H = np.zeros((*flat.shape, r+1), dtype=object)
    for p in range(r+1):
        H[:,:,r-p][level[p]] = (-1)**(r-p)
    for q in range(r, 0, -1):
        width = r-q+1
        a = H[:,:,:width] * level[q][:,:,None]
        sums = sup_sum(sup_sum(a, left).swapaxes(0,1), right).swapaxes(0,1)
        for p in range(q):
            vals = sums[level[p]] * (-1)**(q-p+1)
            update = H[level[p]]
            for shift in range(q-p+1):
                update[:,shift:shift+width] += vals
            H[level[p]] = update
    h = list(map(int, H[0,0]))
    assert h.pop() == 0 and h == h[::-1] and h[0] == (-1)**r * mu
    D = r-1
    g = []
    for i in range(D//2+1):
        g.append(h[i] - sum(c * comb(D-2*k, i-k) for k,c in enumerate(g)))
    assert h == [sum(c * comb(D-2*k,j-k) for k,c in enumerate(g)
                     if k <= j <= D-k) for j in range(D+1)]
    cert = sturm_data(g)
    results.append((name,g,cert))
    print(name, "rank8_transversals", None if hist is None else hist[8],
          "gamma_ascending", g, "(deg,sqfdeg,V-inf,V0,V+inf)", cert, flush=True)

L, R = seven_side(4), seven_side(5)
assert (len(L[0]), len(R[0])) == (35, 56)
test("identity", L, R, list(range(8)), True)
for lam in range(7):
    perm = []
    for i in range(8):
        a,b = (1,0) if i == 7 else (i,1)
        A,B = b,(a+lam*b)%7
        perm.append(7 if not B else A*pow(B,-1,7)%7)
    assert sorted(perm) == list(range(8))
    test("g"+str(lam), L, R, perm, True)

# Binary spike: delete e1,e2. Wheel: delete f1,f2,f1+f2.
spike = [63^1, 63^2] + [v for i in range(2,6) for v in (1<<i,63^(1<<i))]
wheel = [v for i in range(5) for v in (1<<i,(1<<i)^(1<<((i+1)%5))) if v > 3]
assert (len(spike),len(wheel)) == (10,7)
L = binary_side(spike, lambda m: (m & 3, leg_counts(m >> 2,4)))
R = binary_side(wheel, lambda m: m)
for a,b in permutations((1,2,3),2):
    test(f"binary({a},{b})", L, R, [a-1,b-1,(a^b)-1])

# Look for a single exact separator certificate across both seeds.
def sign_at(g,v):
    a,b = v.numerator,v.denominator
    s = sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))
    return (s>0)-(s<0)

if all(cert == (4,4,4,0,0) for _,_,cert in results):
    grid = sorted({Fraction(-a,b) for a in range(1,101) for b in range(1,101)},
                  reverse=True)
    runs = []
    for v in grid:
        signs = {sign_at(g,v) for _,g,_ in results}
        s = signs.pop() if len(signs)==1 else 0
        if not runs or runs[-1][0] != s:
            runs.append((s,[]))
        runs[-1][1].append(v)
    print("common sign regions (sign, simplest tested interior point):",
          [(s,str(min(points,key=lambda v:abs(v.numerator)+v.denominator)))
           for s,points in runs if s])
print("distinct gamma quartics:", len({tuple(g) for _,g,_ in results}))
```
