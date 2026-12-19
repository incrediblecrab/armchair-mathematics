```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import floor
import networkx as nx
import numpy as np
import sympy as sp

t = sp.Symbol("t")
RB, WB, GB = 112, 80, 52
Q, W, S = 1 << RB, 1 << WB, 1 << GB
K = 4  # Also search far enough beyond the rejection threshold to rank near misses.
M = {n: max((k-1)**(n-2*k-2) for k in range(3, (n-2)//2+1))
     for n in range(21, 29)}

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return tuple(c)

def bridge(p, d, q, e):
    a, b = mul(p, q), mul(d, e)
    c = list(a) + [0]*max(0, len(b)+1-len(a))
    for j, v in enumerate(b, 1):
        c[j] -= v
    return tuple(c)

# Coefficient j counts j-edge matchings with sign (-1)^j.
# A rooted shape is the sorted tuple of the rooted shapes of its children.
@cache
def pd(shape):
    p = d = (1,)
    for child in shape:
        q, e = pd(child)
        p, d = bridge(p, d, q, e), mul(d, q)
    return p, d

def shapes(G):
    @cache
    def rooted(v, parent):
        return tuple(sorted(rooted(u, v) for u in G[v] if u != parent))
    ans = {rooted(v, None) for v in G}
    rooted.cache_clear()
    return ans

def pad(p, h):
    return p + (0,)*(h//2+1-len(p))

def deriv(a):
    return tuple((len(a)-1-i)*c for i, c in enumerate(a[:-1]))

def ev(a, m, bits):
    # Numerator at m/2^bits, denominator positive.
    v = a[0]
    for j, c in enumerate(a[1:], 1):
        v = v*m + (c << (bits*j))
    return v

def Z(a):
    return sp.Poly.from_list(list(a), t, domain=sp.ZZ)

def coeff(p):
    return tuple(map(int, p.all_coeffs()))

def refine(f, l, u, bits):
    while u-l > 1:
        m = (l+u)//2
        v = ev(f, m, bits)
        if not v:
            return m, m
        if v < 0:
            l = m
        else:
            u = m
    return l, u

rad = {}

@cache
def bucket(a):
    # Using t=x^2 preserves equality of positive Perron roots.
    # The numerical seed is used only to propose rational endpoints.
    bits = 23
    m = floor(max(np.roots(a).real)*(1 << bits))
    l, u = m-2, m+3
    assert ev(a, l, bits) < 0 < ev(a, u, bits)
    d = a
    while len(d) > 1:
        d = deriv(d)
        assert ev(d, l, bits) > 0  # Taylor shift: a is strictly increasing on [l,infinity).
    fs = [coeff(f) for f, _ in Z(a).factor_list()[1]]
    f, = [f for f in fs if ev(f, l, bits) < 0 < ev(f, u, bits)]
    if f not in rad:
        rad[f] = refine(f, l << (RB-bits), u << (RB-bits), RB)
    return f

def enc(a, l, u):
    # Outward-rounded interval Horner evaluation, endpoints scaled by Q.
    lo = hi = a[0]*Q
    for c in a[1:]:
        lo, hi = (lo*(l if lo >= 0 else u))//Q+c*Q, -((-hi*(u if hi >= 0 else l))//Q)+c*Q
    return lo, hi

# Entries: (weight lower, weight upper, unrooted ID, rooted shape, numerator, denominator).
groups = defaultdict(lambda: defaultdict(list))
expected = [286, 719, 1842, 4766, 12486, 32973]
for h in range(9, 15):
    roots = trees = 0
    for tid, H in enumerate(nx.nonisomorphic_trees(h)):
        ss = shapes(H)
        p = pd(next(iter(ss)))[0]
        a = pad(p, h)
        f = bucket(a)
        l, u = rad[f]
        den = tuple(2*c for c in deriv(a)) + (0,)*(h % 2)
        dl, du = enc(den, l, u)
        assert dl > 0
        for s in ss:
            pp, d = pd(s)
            assert pp == p
            num = pad(d, h-1)
            nl, nu = enc(num, l, u)
            assert nl > 0
            groups[f][h].append((nl*W//du, -((-nu*W)//dl), tid, s, num, den))
        roots += len(ss)
        trees += 1
    assert roots == expected[h-9]
    print("limbs", h, trees, roots, flush=True)

for d, b in [(2,4), (5,1), (3,3), (4,2)]:
    center = (((),)*b,)*(d-1)
    s = (tuple(sorted([()]*(b-1)+[center])),)
    h = 1+d*(b+1)
    v, = [v for v in groups[(1,-6)][h] if v[3] == s]
    assert 12*d*ev(v[4], 6, 0) == ev(v[5], 6, 0)
    print("fixture (d,b), mass, signed matching coefficients:", (d,b), Fraction(1,12*d), pd(s)[0])
print("distinct exact radius buckets:", len(rad), flush=True)

@cache
def gap(n, p):
    # Sturm count in squared-eigenvalue space; bisect in eigenvalue space.
    a = Z(pad(p, n)).sqf_part()
    if a.eval(0) == 0:
        a = a.exquo(Z((1,0)))
    b = a.diff()
    seq = [coeff(a), coeff(b)]
    while b.degree() > 0:
        c = (-a.prem(b if b.LC() > 0 else -b)).primitive()[1]
        assert not c.is_zero
        seq.append(coeff(c))
        a, b = b, c
    def var(signs):
        v = [x > 0 for x in signs if x]
        return sum(x != y for x,y in zip(v, v[1:]))
    inf = var(row[0] for row in seq)
    @cache
    def above(m):
        if m == 0:
            return var(row[-1] for row in seq)-inf
        shift = min(GB, (m & -m).bit_length()-1)
        u, e = (m >> shift)**2, 2*(GB-shift)
        return var(ev(row, u, e) for row in seq)-inf
    assert above(0) >= 2 and above(8*S) == 0
    ends = []
    for rank in [1,2]:
        l, u = 0, 8*S
        while u-l > 1:
            m = (l+u)//2
            if above(m) >= rank:
                l = m
            else:
                u = m
        ends.append((l,u))
    above.cache_clear()
    (l1,u1), (l2,u2) = ends
    return l1-u2, u1-l2, (l1,u1), (l2,u2)

base = {}
for n in M:
    comets = []
    for k in range((n-2)//2+1):
        ell = n-2*k
        G = nx.path_graph(ell)
        G.add_edges_from((0,ell+j) for j in range(k))
        G.add_edges_from((ell-1,ell+k+j) for j in range(k))
        p = pd(next(iter(shapes(G))))[0]
        comets.append((gap(n,p),k,p))
    best,k,p = min(comets, key=lambda a:a[0][1])
    assert all(q == p or v[0] > best[1] for v,_,q in comets)
    base[n] = best,k,p
    print("comet baseline n,k,gap endpoints at scale 2^52:", n,k,best[:2], flush=True)

def parents(shape):
    out = []
    def visit(s, par):
        i = len(out)
        out.append(par)
        for child in s:
            visit(child,i)
    visit(shape,-1)
    return out

@cache
def iscomet(s, r):
    A, B = parents(s), parents(r)
    G = nx.Graph()
    G.add_edges_from((i,p) for i,p in enumerate(A) if p >= 0)
    G.add_edges_from((len(A)+i,len(A)+p) for i,p in enumerate(B) if p >= 0)
    G.add_edge(0,len(A))
    hubs = [i for i in G if G.degree(i) >= 3]
    return (not hubs or
            (len(hubs) == 2 and G.degree(hubs[0]) == G.degree(hubs[1])
             and all(next(iter(G[i])) in hubs for i in G if G.degree(i) == 1)))

def primary(v, z, n, f):
    if v[0]*z[0]*M[n] >= W*W:
        return False
    if v[1]*z[1]*M[n] < W*W:
        return True
    # Resolve even equality rather than deciding with rounded weights.
    test = M[n]*Z(v[4])*Z(z[4])-Z(v[5])*Z(z[5])
    rem = test.rem(Z(f))
    if rem.is_zero:
        return False
    l,u = rad[f]
    c = coeff(rem)
    if l == u:
        return ev(c,l,RB) < 0
    bits = RB
    remseq = [coeff(q.clear_denoms(convert=True)[1]) for q in rem.sqf_part().sturm()]
    def variations(m):
        signs = [ev(q,m,bits) for q in remseq]
        signs = [x > 0 for x in signs if x]
        return sum(x != y for x,y in zip(signs,signs[1:]))
    while not (ev(c,l,bits) and ev(c,u,bits) and variations(l) == variations(u)):
        bits += 32
        l,u = refine(f,l << 32,u << 32,bits)
    return ev(c,l,bits) < 0

stats = defaultdict(Counter)
near = []
for f, bysize in groups.items():
    for vs in bysize.values():
        vs.sort(key=lambda v:v[0])
    for h,j in combinations_with_replacement(sorted(bysize),2):
        n = h+j
        if n not in M:
            continue
        A, B = bysize[h], bysize[j]
        st = stats[n]
        if h == j:
            total = len(A)*(len(A)+1)//2
            same = sum(c*(c+1)//2 for c in Counter(v[2] for v in A).values())
        else:
            total, same = len(A)*len(B), 0
        st["joins"] += total
        st["nonisomorphic"] += total-same
        for i,v in enumerate(A):
            for ix in range(i if h == j else 0,len(B)):
                z = B[ix]
                if v[0]*z[0]*M[n] >= K*K*W*W:
                    break
                strict = primary(v,z,n,f)
                s,r = v[3],z[3]
                p,d = pd(s)
                q,e = pd(r)
                jp = bridge(p,d,q,e)
                g = gap(n,jp)
                best,k,bp = base[n]
                outcome = ("loss" if g[0] > best[1] else "win" if g[1] < best[0]
                           else "tie" if jp == bp else "unresolved")
                st["expanded"] += 1
                if strict:
                    st["primary_"+outcome] += 1
                else:
                    assert outcome == "loss"
                if not iscomet(s,r):
                    near.append((Fraction(g[0],best[1]),Fraction(g[1],best[0]),
                                 n,h,j,s,r,g,k,best,f,strict,outcome))
                if outcome in ("win","unresolved"):
                    print("candidate", n, parents(s), parents(r), g, "baseline",k,best,flush=True)

for n in M:
    print("counts",n,dict(stats[n]))
near.sort(key=lambda a:a[1])
print("expanded-window noncomets:", len(near), "scale:", S)
for a in near[:3]:
    lo,hi,n,h,j,s,r,g,k,best,f,strict,outcome = a
    print("near: ratio",lo,hi,"orders",n,h,j,"root-0 parent lists",parents(s),parents(r),
          "gap and eigenvalue endpoints",g,"comet k and endpoints",k,best,
          "Perron-square factor",f,"primary survivor?",strict,"outcome",outcome)
if near:
    print("closest upper ratio",near[0][1], "all other ratios bounded below by",
          min([Fraction(K)]+[v[0] for v in near[1:]]))
```
