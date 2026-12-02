```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
ds = (20, 24, 28, 29, 32, 33, 40, 41)
controls = {(20,2):1321722842108, (20,4):1326890627952,
            (24,2):1236088201319, (24,4):1243885589593}
scale = 10**12
z = sp.Symbol("z")

def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s-1) & mask

@cache
def span(mask):
    basis = {}
    for v in points(mask):
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    vs = [0]
    for v in basis.values():
        vs += [w ^ v for w in vs]
    return sum(1 << v for v in vs)

def dim(W):
    return W.bit_count().bit_length()-1

hyper = [sum(1 << v for v in range(64) if (a&v).bit_count()%2 == 0)
         for a in range(1,64)]

@cache
def subspaces(W):
    out = {W}
    for V in {W&H for H in hyper} - {W}:
        out.update(subspaces(V))
    return frozenset(out)

rows, qs, full, keys = [], [], [], {}

@cache
def visit(F,T):
    W = span(F|T)
    q = dim(W)
    row = Counter()
    for U in subspaces(W):
        G, P = F&U, T&U
        u = dim(U)
        for B in subsets(P):
            if span(G|B) != U or span(B)&P != B:
                continue
            c = -1 if (G,B) == (F,T) else visit(G,B)
            # Inclusion-exclusion counts lifts vanishing on exactly B among P.
            for X in subsets(P^B):
                l = u-dim(span(B|X))
                row[c,l] += (-1)**X.bit_count()
    terms = tuple(sorted((c,l,n) for (c,l),n in row.items() if n))
    key = (q,bool(F),T.bit_count(),terms)
    if key not in keys:
        p = keys[key] = len(rows)
        rows.append(tuple((p if c < 0 else c,l,n) for c,l,n in terms))
        qs.append(q)
        full.append(bool(F))
    return keys[key]

T = sum(1 << t for t in (1,11,14,15))
tops = {}
for j in range(5):
    F = sum(1 << (s+16*a) for s in (4,5,6,7,8,9,10)
            for a in range(j if s == 6 else 4))
    assert dim(span(F|T)) == 6
    tops[j] = visit(F,T)
print("compressed types, row terms:", len(rows), sum(map(len,rows)), flush=True)

exps = [set() for _ in rows]
for row in rows:
    for c,l,n in row:
        exps[c].add(l)
rmax = max(ds)+4
# A complete ambient flag count is < 2^(r(r+1)/2); a flag has at most
# 2^r subchains and each chain product has coefficient norm at most 2^r.
bits = 8*((rmax*(rmax+1)//2+2*rmax+15)//8)
base = 1 << bits
mask = base-1
E = [[] for _ in rows]
gb = [1]
gammas = {}

def sturm(g):
    p = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ).primitive()[1]
    seq = [p, p.diff().primitive()[1]]
    while True:
        b = seq[-1]
        rem = -seq[-2].prem(b if b.LC() > 0 else -b)
        if rem.is_zero:
            break
        seq.append(rem.primitive()[1])
    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (p.degree(), p.degree()-seq[-1].degree(),
            variations(a.LC()*(-1)**a.degree() for a in seq),
            variations(a.TC() for a in seq))

def isolate(g):
    p = sp.Poly.from_list([(-1)**i*g[i] for i in reversed(range(len(g)))],
                          z, domain=sp.ZZ).primitive()[1]
    for prec in (20,32,48,72):
        roots = p.intervals(eps=sp.Rational(1,10**prec), inf=0)
        assert len(roots) == p.degree() and all(m == 1 for ab,m in roots)
        I = [(Fraction(a),Fraction(b)) for (a,b),m in roots]
        assert I[0][0] > 0 and all(b<c for (_,b),(c,_) in zip(I,I[1:]))
        L = [(scale*c)//b for (_,b),(c,_) in zip(I,I[1:])]
        U = [(scale*e)//a for (a,_),(_,e) in zip(I,I[1:])]
        if L == U:
            return I,L
    raise ArithmeticError("ratio unresolved on requested grid")

def certificate(d):
    gaps, roots = {}, {}
    for j in (2,4,0,1,3):
        g = gammas[d,j]
        st = sturm(g)
        print("d,j, positive constant, (degree,sf,V-,V0):",
              d,j,g[0]>0,st,flush=True)
        if g[0] <= 0 or st[0] != st[1] or st[2]-st[3] != st[1]:
            print("RECHECK gamma ascending:",g,flush=True)
            continue
        roots[j],gaps[j] = isolate(g)
        if (d,j) in controls:
            assert min(gaps[j]) == controls[d,j]
    if len(gaps) != 5:
        return
    grid = list(zip(*(gaps[j] for j in range(5))))
    print("closest (1-based magnitude index, ratio floor at 10^12), j=0..4:",
          [(gaps[j].index(min(gaps[j]))+1,min(gaps[j])) for j in range(5)])
    print("first three fixed-index rows, j=0..4:", grid[:3])
    orders = [tuple(sorted(range(5),key=lambda j:v[j])) if len(set(v)) == 5
              else ("unresolved",v) for v in grid]
    print("all indexed gaps: consecutive index range -> j in increasing ratio order:",
          [(s[0][0],s[-1][0],o) for o,grp in groupby(enumerate(orders,1),key=lambda x:x[1])
           for s in [list(grp)]])
    nodes = []
    for i in range(len(grid)):
        lo = max(I[i][1] for I in roots.values())
        hi = min(I[i+1][0] for I in roots.values())
        if lo >= hi:
            nodes.append(None)
            continue
        for b in range(1,1001):
            t = Fraction((lo*b)//1+1,b)
            if t < hi:
                break
        else:
            t = (lo+hi)/2
        nodes.append(t)
        for j in range(5):
            g = gammas[d,j]
            a,b = t.as_integer_ratio()
            v = sum(c*(-a)**n*b**(len(g)-1-n) for n,c in enumerate(g))
            assert (-1)**(i+1)*v > 0
    print("common interior sign nodes for Gamma(-z):", ",".join(map(str,nodes)),
          "elapsed:",round(monotonic()-start,2),flush=True)

for h in range(max(ds)-1):
    if h:
        gb = [1]+[gb[i-1]+(gb[i]<<i) for i in range(1,h)]+[1]
    A,V = {},{}
    for p,row in enumerate(rows):
        vals = [(h-i,m*v) for i,(m,v) in enumerate(zip(gb,E[p])) if v]
        for l in exps[p]:
            A[p,l] = sum(v << (l*b) for b,v in vals)
            V[p,l] = sum(v << ((bits+l)*b) for b,v in vals)
        q,r = qs[p],h+qs[p]
        if h and not full[p]:
            ep = 0
        elif not r:
            ep = 1
        else:
            a = sum(n*A[c,l] for c,l,n in row)
            v = sum((n*V[c,l]) << (bits*(q-qs[c])) for c,l,n in row)
            # ep = (-1)^r (K^{-1})_{0,p}(base), from (K^{-1}) K = delta.
            ep,rem = divmod(a-(v << bits),mask)
            assert rem == 0
            if h+2 in ds and p in tops.values():
                packed = (-1)**r*(ep+v)
                H = []
                for _ in range(r):
                    H.append(packed & mask)
                    packed >>= bits
                assert packed == 0 and H == H[::-1]
                g = []
                for i in range((r-1)//2+1):
                    g.append(H[i]-sum(c*comb(r-1-2*k,i-k) for k,c in enumerate(g)))
                assert all(H[i] == sum(c*comb(r-1-2*k,i-k) for k,c in enumerate(g)
                                       if 0 <= i-k <= r-1-2*k) for i in range(r))
                for j,t in tops.items():
                    if p == t:
                        gammas[h+2,j] = g
        E[p].append(ep)
        for l in exps[p]:
            A[p,l] += ep
            V[p,l] += ep
    if h+2 in ds:
        certificate(h+2)
assert len(gammas) == 40
```
