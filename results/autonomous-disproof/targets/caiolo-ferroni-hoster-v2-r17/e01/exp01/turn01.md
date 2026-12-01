```python
from functools import cache
from itertools import permutations
from math import comb
import sympy as sp

def gamma(d, r, q, n):
    @cache
    def G(i, a):
        if a == 0 or a == i:
            return 1
        return G(i-1, a-1) + q**a * G(i-1, a)

    @cache
    def flags(i, j, mask):
        if mask == 0:
            return 1
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum(G(i, k-b) * (n if (j, b) == (2, 1) else 1)
                   * flags(k-b, b, rest)
                   for b in range(j+1) if 0 <= k-b <= i)

    full = (1 << (r-1)) - 1
    beta = [flags(d, 2, mask) for mask in range(full+1)]
    for h in range(r-1):
        bit = 1 << h
        for mask in range(full+1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0] * ((r-1)//2 + 1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return g

@cache
def det_terms(k):
    return [(p, (-1)**sum(p[i] > p[j] for i in range(k) for j in range(i+1,k)))
            for p in permutations(range(k))]

def hermite_minors(g):
    # For a = lc(Gamma), the monic polynomial with roots a times the
    # roots of Gamma has descending coefficients 1, b, ac, a^2 d, ...
    m, a = len(g)-1, g[-1]
    h = [1] + [g[m-i] * a**(i-1) for i in range(1,m+1)]
    sums = [m]
    for j in range(1,2*m-1):
        v = sum(h[i]*sums[j-i] for i in range(1,min(m,j-1)+1))
        sums.append(-v - (j*h[j] if j <= m else 0))
    out = []
    for k in range(2,m+1):
        v = 0
        for p, sign in det_terms(k):
            term = sign
            for i in range(k):
                term *= sums[i+p[i]]
            v += term
        out.append(v)
    return out

def differences(row):
    col = []
    while row:
        col.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    return col

def sturm(g):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(g[::-1], t, domain=sp.QQ).sqf_part()
    chain = p.sturm()
    signs = lambda xs: [int(sp.sign(x)) for x in xs if x]
    left = signs([h.LC()*(-1)**h.degree() for h in chain])
    right = signs([h.eval(0) for h in chain])
    var = lambda s: sum(x != y for x,y in zip(s,s[1:]))
    return p.degree(), left, right, var(left), var(right)

def test(d, r, n0):
    m = (r-1)//2
    D = comb(d,2)
    # Each flag has q-degree <= D, and is affine in n. Newton sum j
    # is homogeneous of degree j in Gamma's coefficients, hence the
    # order-k Hermite determinant has degree k(k-1) in those coefficients.
    weights = [1]*(m+1) + [k*(k-1) for k in range(2,m+1)]
    labels = [f"gamma_{i}" for i in range(m+1)] + [f"Hermite_{k}" for k in range(2,m+1)]
    tables = [[] for _ in weights]
    for q in range(2, 3+D*max(weights)):
        base = gamma(d,r,q,n0)
        step = [b-a for a,b in zip(base,gamma(d,r,q,n0+1))]
        at = lambda v: [a+v*b for a,b in zip(base,step)]
        if q == 2:
            print("rank",r,"q=2, n=",n0,"Gamma ascending",base,
                  "increment per extra line point",step,"Sturm",sturm(base),flush=True)
        for u in sorted(set(range(max(weights)+1)) | {q, q*q, q**3, q**5}):
            g = at(u)
            vals = g + hermite_minors(g)
            if min(vals) <= 0 and len(sp.factorint(q)) == 1:
                deg, L, R, vl, vr = sturm(g)
                if vl-vr < deg and g[0] > 0:
                    print("COUNTEREXAMPLE d,r,q,n =",d,r,q,n0+u,
                          "Gamma ascending",g,"Sturm", (deg,L,R,vl,vr),flush=True)
                    return True
            if u <= max(weights):
                if u == 0:
                    rows = [[] for _ in weights]
                for i,w in enumerate(weights):
                    if u <= w and q-2 <= D*w:
                        rows[i].append(vals[i])
        for i,row in enumerate(rows):
            if row:
                tables[i].append(differences(row))
    # Exact coefficients in binom(q-2,i)*binom(n-n0,j). A positive
    # constant and no negative coefficient prove positivity for ALL
    # integer q>=2,n>=n0, not just for points in the interpolation grid.
    for name,tab in zip(labels,tables):
        cols = [differences(list(c)) for c in zip(*tab)]
        nz = [(i,j,v) for j,col in enumerate(cols) for i,v in enumerate(col) if v]
        neg = [(i,j,v) for i,j,v in nz if v<0]
        print(name,"constant",cols[0][0],"bidegree",
              (max(i for i,j,v in nz),max(j for i,j,v in nz)),
              "nonzero",len(nz),"negative",len(neg),
              "first negative",neg[:1],flush=True)
    return False

if not test(6,6,2):
    test(7,9,3)
```
