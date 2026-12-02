```python
from math import comb
from collections import Counter
import sympy as sp

t = sp.symbols("t")

def lower_sum(rank, flats, chow=False):
    # Prop. 4.6 for F*. For H*, eliminate F*(top) in Prop. 4.7;
    # the kernel on a proper flat changes from [d+1]_x to [d]_x.
    out = [0] * (rank + 1 - int(chow))
    for k, multiplicity, f in flats:
        d = rank - k
        assert d > 0 and len(f) == k + 1
        m = (-1)**(d + 1) * multiplicity
        for i, v in enumerate(f):
            for j in range(d + 1 - int(chow)):
                out[i+j] += m * v
    return out

def gamma(h):
    h = h.copy()
    n = len(h) - 1
    g = []
    for i in range(n//2 + 1):
        v = h[i]
        g.append(v)
        for j in range(n - 2*i + 1):
            h[i+j] -= v * comb(n - 2*i, j)
    assert not any(h)
    return tuple(g)

B = [[1]]
for k in range(1, 12):
    B.append(lower_sum(k, [(j, comb(k,j), B[j]) for j in range(k)]))

def reference(r, s):
    u = r - s
    T = {}
    proper = []
    for a in range(s+1):
        for b in range(u+1):
            k = a+b
            choices = comb(s,a)*comb(u,b)
            if k <= r-1:
                proper.append((k, choices*2**a*5**b, B[k]))
            if k > r-2:
                continue
            below = []
            for i in range(a+1):
                for j in range(b+1):
                    n = comb(a,i)*comb(b,j)
                    below.append((i+j, n*2**i*5**j, B[i+j]))
                    if (i,j) != (a,b):
                        below.append((i+j+1, n, T[i,j]))
            T[a,b] = lower_sum(k+1, below)
            proper.append((k+1, choices, T[a,b]))
    h = lower_sum(r, proper, chow=True)
    total = 2**s * 5**u
    partials = s*(total//2) + u*(total//5)
    assert h[0] == partials
    assert sum(n for k,n,f in proper if k == r-1) == partials + comb(r,2)
    return gamma(h)

def correction(r):
    k = r-1
    uniform = lower_sum(k, [(j, comb(r,j), B[j]) for j in range(k)])
    g = gamma([a-r*b for a,b in zip(uniform, B[k])])
    assert g[0] == -1
    return g

def count_by_translation(r,s,p):
    a = [1] + [0]*(p-1)
    for n in [2]*s + [5]*(r-s):
        a = [sum(a[(i-j)%p] for j in range(n)) for i in range(p)]
    assert sum(a) == 2**s * 5**(r-s)
    return [a[(-1-c)%p] for c in range(p)]

def polynomial(g, delta, C):
    return sp.Poly.from_list([a+C*b for a,b in zip(g,delta)][::-1], t,
                             domain=sp.ZZ)

def separators(polys):
    # Increasing from -infinity to 0; isolate first, then verify signs exactly.
    d = polys[0].degree()
    boxes = []
    for f in polys:
        iv = f.intervals(eps=sp.Rational(1,10**9))
        if (f.degree() != d or len(iv) != d or
                any(m != 1 or hi >= 0 for (lo,hi),m in iv)):
            return None
        boxes.append([ab for ab,m in iv])
    cuts = []
    for k in range(1,d):
        lo = max(row[k-1][1] for row in boxes)
        hi = min(row[k][0] for row in boxes)
        if lo >= hi:
            return None
        for q in range(1,4097):
            z = sp.Rational(sp.ceiling(q*hi)-1, q)
            if lo < z < hi:
                break
        else:
            z = (lo+hi)/2
        cuts.append(z)
    for f in polys:
        signs = [(-1)**d * sp.sign(f.LC())] + [
            sp.sign(f.eval(z)) for z in cuts+[0]]
        assert all(a*b == -1 for a,b in zip(signs,signs[1:]))
    return cuts

for r in (9,11):
    delta = correction(r)
    print("rank",r,"gamma slope per balanced transversal",delta)
    joint = []
    failures = []
    for s in (1,r//2,r-1):
        g = reference(r,s)
        # Fix points on all legs except one size-5 leg: at most one completion.
        cap = 2**s * 5**(r-s-1)
        distinct = {}
        ends_observed = []
        print(" s",s,"reference gamma",g,"packing bound",cap)
        for p in (7,31):
            counts = count_by_translation(r,s,p)
            assert max(counts) <= cap
            ends_observed.extend(counts)
            histogram = Counter()
            for C in sorted(set(counts)):
                if C not in distinct:
                    f = polynomial(g,delta,C)
                    distinct[C] = (f.degree(), int(f.count_roots(-sp.oo,0)))
                deg,neg = distinct[C]
                histogram[deg,neg] += 1
                if (deg,neg) != ((r-1)//2, (r-1)//2):
                    failures.append((r,s,p,counts.index(C),C))
            print("  p",p,"C range",(min(counts),max(counts)),
                  "distinct C by (degree,negative Sturm count)",dict(histogram))
        print("  distinct C across both fields",len(distinct))
        ends = [polynomial(g,delta,C) for C in (0,cap)]
        cuts = separators(ends)
        print("  separators for [0,packing bound]",cuts)
        if cuts is None:
            print("  observed-range separators",separators([
                polynomial(g,delta,C) for C in (min(ends_observed),max(ends_observed))]))
        joint.extend(ends)
    print(" common separators across all three s and full packing ranges",separators(joint))
    print(" failed cases",failures)
```
