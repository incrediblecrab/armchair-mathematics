```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd
from tempfile import mkdtemp
from pathlib import Path
import gzip, json, sympy as sp

@cache
def gb(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q, n-1, k-1) + q**k * gb(q, n-1, k)

@cache
def span(s, j, k):
    if k < j:
        return 0
    n = (s**j-1)//(s-1)
    if n < k:
        return 0
    return comb(n, k) - sum(gb(s, j, h)*span(s, h, k) for h in range(j))

@cache
def eligible(s, j, k, deficiency):
    return sum(gb(s, j, h)*span(s, h, k)
               for h in range(max(0, k-deficiency+1), min(j, k)+1))

def lower(r, terms, want_h):
    layers = [[0]*(1+j//2) for j in range(r)]
    for m, j, f in terms:
        for i, c in enumerate(f):
            layers[j][i] += m*c
    def transform(offset):
        z = [0]*(1+(r-offset)//2)
        for j, layer in enumerate(layers):
            h = r-j
            for k in range((h-offset)//2+1):
                c = (-1)**(h+1+k)*comb(h-offset-k, k)
                for i, v in enumerate(layer):
                    z[i+k] += c*v
        return tuple(z)
    return transform(0), transform(1) if want_h else None

@cache
def prod_f(q, i, k):
    if i+k == 0:
        return (1,)
    return lower(i+k, ((gb(q,i,u)*comb(k,v), u+v, prod_f(q,u,v))
                       for u in range(i+1) for v in range(k+1)
                       if u+v < i+k), False)[0]

def gammas(a, bmax, q, s):
    fs, gs = [], []
    for j in range(bmax+1):
        terms = [(gb(s,j,h), a+h, fs[h]) for h in range(j)]
        for i in range(a):
            first = gb(q,a,i)
            for k in range(a+j-i):
                n = eligible(s,j,k,a-i)
                if n:
                    terms.append((first*n, i+k, prod_f(q,i,k)))
        f, g = lower(a+j, terms, True)
        fs.append(f)
        gs.append(g)
    return gs

# Reconstruct the entire bivariate gamma vector, not a fit to field samples.
# Each flag has at most one second-factor subset-choice binomial, k <= 13.
# Thus 13! clears denominators. A first-factor subspace flag has q-degree
# <= C(a,2); the s-degree is <= C(b,2)+(b-1)(a+b-1).
# The l1 norm of each cleared coefficient polynomial is bounded by
# 4^r(r+1)^(r+3)(r!)^4(2r)^r: split each flag rank into first/second
# ranks, expand spanning by subspace Mobius inversion, use one multinomial
# bound r! each for first subspace flags, second subspace flags, Boolean
# flags, and denominator clearing. The falling factorial contributes (2r)^r.
L = factorial(13)
W = 384
B = 1 << W
assert 4**14*15**17*factorial(14)**4*28**14 < B//2

def power_coeffs(values):
    diffs = list(values)
    newton = []
    for k in range(len(values)):
        v, rem = divmod(diffs[0], factorial(k))
        assert not rem
        newton.append(v)
        diffs = [b-a for a,b in zip(diffs,diffs[1:])]
    p = []
    for k in reversed(range(len(newton))):
        nxt = [0]+p
        for i,v in enumerate(p):
            nxt[i] -= k*v
        nxt[0] += newton[k]
        p = nxt
    return p

def unpack(n, maxdeg):
    terms = []
    while n:
        c = n & (B-1)
        if c >= B//2:
            c -= B
        terms.append(c)
        n = (n-c) >> W
        assert len(terms) <= maxdeg+1
    return terms

def evaluate(P, q, s):
    ans = []
    for p in P:
        v = sum(c*q**m*s**n for m,n,c in p)
        z, rem = divmod(v,L)
        assert not rem
        ans.append(z)
    return tuple(ans)

t = sp.Symbol("t")
@cache
def edge_cert(co):
    p = sp.Poly.from_list(list(reversed(co)), t, domain=sp.QQ)
    sq = p.sqf_part()
    return int(p.degree()), int(sq.degree()), int(sq.count_roots(-sp.oo,0))

def leading_edges(P, u, v):
    heights, lc = [], []
    for p in P:
        h = max(u*m+v*n for m,n,c in p)
        c0 = sum(c for m,n,c in p if u*m+v*n == h)
        if not c0:
            sums = {}
            for m,n,c in p:
                e = u*m+v*n
                sums[e] = sums.get(e,0)+c
            h = max(e for e,c in sums.items() if c)
            c0 = sums[h]
        assert c0 > 0
        heights.append(h)
        lc.append(c0)
    hull = []
    for i,hi in enumerate(heights):
        while len(hull) >= 2:
            j,k = hull[-2:]
            if (heights[k]-heights[j])*(i-k) > (hi-heights[k])*(k-j):
                break
            hull.pop()
        hull.append(i)
    for j,k in zip(hull,hull[1:]):
        co = [lc[i] if (heights[i]-heights[j])*(k-j) ==
              (heights[k]-heights[j])*(i-j) else 0 for i in range(j,k+1)]
        content = gcd(*co)
        yield -Fraction(heights[k]-heights[j], k-j), tuple(c//content for c in co)

store = {}
rays = [(u,v) for u in range(1,9) for v in range(1,9) if gcd(u,v)==1]
stats = [0,0,0]
exceptions = []
for a in range(3,12):
    bm = 14-a
    dq = comb(a,2)
    rows = [gammas(a,bm,q,B) for q in range(dq+1)]
    checks = {(q,s):gammas(a,bm,q,s) for q,s in ((2,3),(5,2),(67,49))}
    for b in range(max(3,9-a),bm+1):
        ds = comb(b,2)+(b-1)*(a+b-1)
        P = []
        for i in range(len(rows[0][b])):
            cs = power_coeffs([row[b][i]*L for row in rows])
            P.append([(m,n,c) for m,z in enumerate(cs)
                      for n,c in enumerate(unpack(z,ds)) if c])
        for (q,s), check in checks.items():
            assert evaluate(P,q,s) == check[b]
        store[f"{a},{b}"] = P
        for u,v in rays:
            for scale,co in leading_edges(P,u,v):
                d, dsq, neg = edge_cert(co)
                stats[0] += 1
                stats[1] += dsq < d
                stats[2] += neg != dsq
                if (dsq < d or neg != dsq) and len(exceptions)<12:
                    exceptions.append((a,b,u,v,str(scale),co,(d,dsq,neg)))
    print("first rank",a,"complete",flush=True)

out = Path(mkdtemp(prefix="pg-freeproduct-",dir=".")) / "coeffs.json.gz"
with gzip.open(out,"wt",encoding="ascii") as f:
    json.dump({"denominator":L,"polynomials":store},f,separators=(",",":"))
print("artifact",str(out),"bytes",out.stat().st_size)
print("rank splits",len(store),"primitive rays",len(rays),
      "edges, repeated-root edges, edges with nonnegative/nonreal residual roots",stats)
print("first exceptional edges",exceptions)
for key in ("4,5","11,3","3,11"):
    print("leading anchor",key,"u:v=2:1",
          [(str(scale),co,edge_cert(co)) for scale,co in leading_edges(store[key],2,1)])
```
