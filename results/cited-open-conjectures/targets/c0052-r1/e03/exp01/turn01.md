```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations
from math import comb, gcd, prod
from fractions import Fraction
import sys
import sympy as sp

sys.set_int_max_str_digits(0)
s = sp.Symbol("s")
CAP = 21

@lru_cache(None)
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@lru_cache(maxsize=60000)
def transitions(N, a, b, r):
    c = N + 1 - a - b
    out = []
    # Write X/x=1+A, Y/y=1+B, Z/z=1+C'. Then
    # A=h(1+B)(1+C') and cyclically, with h=u*y*z/x.
    # Multivariate Lagrange inversion gives the binomial product below.
    # Its Jacobian determinant is 1-uv-uw-vw-2uvw, where u=A/(1+A)
    # and v,w are its cyclic counterparts.
    for h in range(r + 1):
        for j in range(r - h + 1):
            k = r - h - j
            aa, bb = a + r - 2*h, b + r - 2*j
            if min(aa, bb) < 0 or aa + bb > CAP:
                continue
            U, V, W = a+j+k, b+h+k, c+h+j
            x, y, z = C(U,h), C(V,j), C(W,k)
            if not x*y*z:
                continue
            xx, yy, zz = C(U-1,h-1), C(V-1,j-1), C(W-1,k-1)
            weight = x*y*z - xx*yy*z - xx*y*zz - x*yy*zz - 2*xx*yy*zz
            assert weight >= 0
            if weight:
                out.append((aa, bb, weight))
    return tuple(out)

def insert(F, N, r):
    G = defaultdict(int)
    for (a,b), value in F.items():
        for aa,bb,w in transitions(N,a,b,r):
            G[aa,bb] += value*w
    return G

def variations(signs):
    signs = [q for q in signs if q]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(g):
    q = sp.Poly.from_list([(-1)**j*v for j,v in enumerate(g)], s, domain=sp.ZZ)
    f = q.sqf_part()
    sfdeg = f.degree()
    zero = int(f.TC() == 0)
    if zero:
        f = f.exquo(sp.Poly(s, s, domain=sp.ZZ))
    chain = [f]
    if f.degree():
        chain.append(f.diff())
        while chain[-1].degree():
            B = chain[-1]
            # Positive leading coefficient makes prem a positive multiple of rem.
            R = -chain[-2].prem(B if B.LC() > 0 else -B)
            assert R
            chain.append(R.primitive()[1])
    vm = variations([sp.sign(f.LC())*(-1)**f.degree() for f in chain])
    vz = variations([sp.sign(f.TC()) for f in chain])
    vp = variations([sp.sign(f.LC()) for f in chain])
    return sfdeg, zero, vm, vz, vp

def log2floor(num, den):
    k = num.bit_length() - den.bit_length()
    return k - int((num < (den << k)) if k >= 0 else ((num << -k) < den))

def check(F, N, i, family, L, b, stats, margins):
    d = N//2 - i
    m = d//2
    c = [F.get((2*i + (N+1)%2, 2*j + N%2), 0) for j in range(9)]
    assert c[0] > 0
    if (family,L,b,i) == ("original",4,1,2):
        assert c == [25342947899388, 97334301780617531, 26846437069451225709,
                     1411740414891147374101, 21805443031454534685404,
                     123271091114573716964715, 285917794391234077384576,
                     285917794391234077384576, 123271091114573716964715]
    g = []
    for j in range(min(m,8)+1):
        g.append(c[j] - sum(g[k]*C(d-2*k,j-k) for k in range(j)))
    tag = family,L,b,i
    if m <= 8:
        assert all(c[j] == sum(v*C(d-2*k,j-k) for k,v in enumerate(g))
                   for j in range(9))
        sf, zero, vm, vz, vp = sturm(g)
        stats["Sturm rows"] += 1
        stats["Sturm sum m"] += m
        stats["distinct positive Q roots"] += vz-vp
        stats["zero Q roots"] += zero
        if tag == ("original",4,1,2):
            content = reduce(gcd,g)
            print("checkpoint", tag, "d", d, "gamma/content", [v//content for v in g],
                  "content", content, "sqf, zero, V(-inf,0,+inf)", (sf,zero,vm,vz,vp),
                  flush=True)
        if zero + vz-vp != sf:
            print("STURM FAILURE", tag, "d", d, "gamma", g,
                  "sqf, zero, variations", (sf,zero,vm,vz,vp), flush=True)
            raise SystemExit
        return

    stats["Hankel rows"] += 1
    content = reduce(gcd,g)
    g = [v//content for v in g]
    base = g[0]
    # Scale each root of monic Q by base, so all Newton sums are integers.
    A = [1] + [(-1)**k*g[k]*base**(k-1) for k in range(1,9)]
    p = [m]
    for k in range(1,9):
        p.append(-k*A[k] - sum(A[j]*p[k-j] for j in range(1,k)))

    for shift, size in [(0,5),(1,4)]:
        @lru_cache(None)
        def det(rows,cols):
            if len(rows) == 1:
                return p[rows[0]+cols[0]+shift]
            a = rows[-1]
            return sum((-1)**((len(rows)-1+j)%2)*p[a+b0+shift]*
                       det(rows[:-1],cols[:j]+cols[j+1:])
                       for j,b0 in enumerate(cols))

        for h in range(1,size+1):
            for I in combinations(range(size),h):
                v = det(I,I)
                stats["positive minors" if v>0 else "zero minors" if v==0 else "negative minors"] += 1
                if v < 0:
                    exact = Fraction(v, base**(2*sum(I)+h*shift))
                    print("NEGATIVE MINOR", tag, "N,d,m", (N,d,m), "shift", shift,
                          "I", I, "exact minor", exact, "first coefficients", c, flush=True)
                    raise SystemExit
                if tag == ("original",4,4,0) and shift == 0 and I == (0,1):
                    print("Hankel checkpoint", tag, "m", m, "ordinary I", I,
                          "minor", Fraction(v,base**2), flush=True)
                if h == size and v > 0:
                    den = prod(p[2*a+shift] for a in I)
                    margins[shift].append(log2floor(v,den))
        det.cache_clear()

def composition(family,L,b):
    if family == "original":
        return (2,)*L + (5,)*L + (3,)*b
    if family == "reversed":
        return (3,)*b + (5,)*L + (2,)*L
    return (2,)*L + (5,)*(L//2) + (3,)*b + (5,)*(L//2)

totals = Counter()
for family in ("original","reversed","balanced split"):
    for L in (4,8,16,32):
        trie = {}
        for b in range(1,L+1):
            node = trie
            for r in composition(family,L,b):
                node = node.setdefault(r,{})
            node[0] = b
        stats, margins = Counter(), defaultdict(list)
        def visit(node,F,N):
            if 0 in node:
                for i in range(3):
                    check(F,N,i,family,L,node[0],stats,margins)
            for r,child in node.items():
                if r:
                    visit(child,insert(F,N,r),N+r)
        visit(trie,{(1,0):1},0)
        totals.update(stats)
        print(family, "L", L, dict(stats),
              "range floor(log2(det/product diagonal)), ordinary then shifted",
              [(min(margins[j]),max(margins[j])) for j in (0,1)], flush=True)
print("TOTAL", dict(totals), flush=True)
```
