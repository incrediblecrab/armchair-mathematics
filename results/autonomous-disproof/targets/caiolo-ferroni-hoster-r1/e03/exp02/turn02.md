```python
from math import comb
from fractions import Fraction
import sympy as sp

# Certify the same spike family symbolically in the leg sizes.
# Write n_i = 2 + u_i. The requested sizes correspond to u_i = 0 or 3.
# For a fixed j-set J, extract [prod_{i in J} u_i] directly from the flats.
def lower(rank, terms, chow=False):
    a = [0] * (rank + 1 - int(chow))
    for k, count, f in terms:
        d = rank - k
        assert d > 0 and len(f) == k + 1
        w = (-1)**(d + 1) * count
        for i, v in enumerate(f):
            for h in range(d + 1 - int(chow)):
                a[i+h] += w*v
    return a

def gamma(h):
    a = h.copy()
    n = len(a)-1
    g = []
    for j in range(n//2+1):
        g.append(a[j])
        for i in range(n-2*j+1):
            a[j+i] -= g[-1]*comb(n-2*j,i)
    assert not any(a)
    return tuple(g)

B = [[1]]
for k in range(1,11):
    B.append(lower(k, [(i,comb(k,i),B[i]) for i in range(k)]))

def coefficient_rows(r):
    # T[k,j]: coefficient for a fixed J in augmented F* of a through-tip
    # flat on k legs containing J. A supporting i-set must contain J.
    T = {}
    for k in range(r-1):
        for j in range(k+1):
            no_tip = [(i,comb(k-j,i-j)*2**(i-j),B[i]) for i in range(j,k+1)]
            tip = [(i+1,comb(k-j,i-j),T[i,j]) for i in range(j,k)]
            T[k,j] = lower(k+1,no_tip+tip)
    rows = []
    for j in range(r):
        no_tip = [(i,comb(r-j,i-j)*2**(i-j),B[i]) for i in range(j,r)]
        tip = [(i+1,comb(r-j,i-j),T[i,j]) for i in range(j,r-1)]
        rows.append(gamma(lower(r,no_tip+tip,chow=True)))
    return rows

def correction(r):
    k = r-1
    U = lower(k, [(i,comb(r,i),B[i]) for i in range(k)])
    return gamma([a-r*b for a,b in zip(U,B[k])])

def margins(polys, cuts):
    # Points run from 0 down to -infinity. Clear denominators by q^degree.
    d = len(polys[0])-1
    out = []
    for i, z in enumerate([Fraction(0)]+cuts):
        p,q = z.numerator,z.denominator
        out.append(min((-1)**i * sum(a*p**k*q**(d-k) for k,a in enumerate(g))
                       for g in polys))
    return out+[min(g[-1] for g in polys)]

def isolate_common(polys):
    t = sp.symbols("t")
    d = len(polys[0])-1
    boxes = []
    for g in polys:
        f = sp.Poly.from_list(list(g[::-1]),t,domain=sp.ZZ)
        iv = f.intervals(eps=sp.Rational(1,10**12))
        if len(iv) != d or any(m != 1 or b >= 0 for (a,b),m in iv):
            return None
        boxes.append([ab for ab,m in iv])
    cuts = []
    for k in range(1,d):
        lo = max(row[k-1][1] for row in boxes)
        hi = min(row[k][0] for row in boxes)
        if lo >= hi:
            return None
        for q in range(1,10001):
            z = sp.Rational(sp.ceiling(q*hi)-1,q)
            if lo < z < hi:
                break
        else:
            z = (lo+hi)/2
        cuts.append(Fraction(int(z.p),int(z.q)))
    return cuts[::-1]

anchors = {
    9: (4,(150000,37639832,588960638,1273338438,227050144)),
    11: (5,(1850000,1890395680,85201000818,613706482503,815355627542,102515417792))
}
for r in (9,11):
    R = coefficient_rows(r)
    delta = correction(r)
    s,expected = anchors[r]
    rebuilt = tuple(sum(comb(r-s,j)*3**j*R[j][k] for j in range(r-s+1))
                    for k in range(len(delta)))
    assert rebuilt == expected
    # For every choice of omitted leg h, C <= prod_{i != h} n_i.
    # Their average gives the symmetric upper endpoint e_{r-1}(n)/r.
    # Certify both endpoints after multiplying G by r.
    left, right = [], []
    for j,g in enumerate(R):
        w = (r-j)*2**(r-1-j)  # coefficient of the fixed J in e_{r-1}(n)
        assert g[0] == w
        left.append(tuple(r*a for a in g))
        right.append(tuple(r*a+w*b for a,b in zip(g,delta)))
    cuts = [Fraction(-1,q) for q in ((15,3,1) if r==9 else (40,8,2,1))]
    both = left+right
    if min(margins(both,cuts)) <= 0:
        cuts = isolate_common(both)
    print("rank",r,"coefficient polynomials per endpoint",len(R),
          "anchor matches",rebuilt == expected)
    print("symmetric packing endpoint common cuts (0 toward -infinity):",cuts)
    if cuts is not None:
        print("minimum signed cleared evaluations, reference:",margins(left,cuts))
        print("minimum signed cleared evaluations, upper bound:",margins(right,cuts))
        assert min(margins(both,cuts)) > 0
    print("highest squarefree coefficient of reference gamma:",R[-1])
```
