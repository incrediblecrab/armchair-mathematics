```python
from collections import Counter
from itertools import product
from math import comb, factorial, prod

def direct_H(m):
    h = {(0, 0, 0): 1}
    for i, n in enumerate(m):
        j = (i + 1) % 3
        for _ in range(n):
            g = Counter(h)
            for d, w in h.items():
                e = list(d)
                e[i] += 1
                g[tuple(e)] += w
                e[j] += 1
                g[tuple(e)] += w
            h = g
    return h

def ferrers_line(m, k):
    # z0=w1/w0, z1=w2/w1, z2=t*w0/w2. Fix column counts
    # k_i=m_i+d_(i-1)-d_i; the t exponent is d2.
    N = sum(m)
    heights = [0]*k[2] + [m[2]]*k[1] + [m[1]+m[2]]*k[0]
    shifts = Counter(h-j for j, h in enumerate(heights))
    # Euler numerator of sum_{l>=0} prod_j(l+height_j-j) X^l.
    # Insert 0,-1,... and 1,2,... first, so the endpoint weights
    # in the differential recurrence stay nonnegative.
    order = []
    if shifts:
        for a in list(range(0, min(shifts)-1, -1)) + list(range(1, max(shifts)+1)):
            assert shifts[a] > 0
            order.append(a)
            shifts[a] -= 1
        order += list(shifts.elements())
    f = [1]
    for i, a in enumerate(order):
        lo = next(j for j, v in enumerate(f) if v)
        hi = next(j for j in reversed(range(len(f))) if f[j])
        assert lo+a >= 0 and i+1-a-hi >= 0
        g = [0]*(len(f)+1)
        for j, v in enumerate(f):
            g[j] += (j+a)*v
            g[j+1] += (i+1-a-j)*v
        f = g
    den = prod(factorial(n) for n in k)
    assert all(v >= 0 and v % den == 0 for v in f)
    p = [v//den for v in reversed(f)]
    assert sum(p)*den == factorial(N)
    return p

def lc_interval(p):
    nz = [i for i, v in enumerate(p) if v]
    return (not nz or len(nz) == nz[-1]-nz[0]+1) and all(
        b*b >= a*c for a,b,c in zip(p,p[1:],p[2:]))

lines = terms = 0
for m in product(range(7), repeat=3):
    N = sum(m)
    expected = direct_H(m)
    rebuilt = {}
    for k0 in range(N+1):
        for k1 in range(N-k0+1):
            k = (k0, k1, N-k0-k1)
            p = ferrers_line(m,k)
            assert lc_interval(p)
            for d2,v in enumerate(p):
                if v:
                    d0 = m[0]+d2-k0
                    d1 = m[1]+d0-k1
                    rebuilt[d0,d1,d2] = v
            lines += 1
    assert rebuilt == expected
    terms += len(rebuilt)
print("independent Ferrers reconstruction: 343 power triples,", lines,
      "complete diagonal lines,", terms, "positive coefficients; all match")

for m,k in [((1,1,1),(1,1,1)), ((2,3,5),(2,3,5)),
            ((11,23,37),(31,17,23)), ((17,64,129),(41,86,83))]:
    p = ferrers_line(m,k)
    assert lc_interval(p)
    nz = [(j,v) for j,v in enumerate(p) if v]
    print("m,k:",m,k,"d2 support:",(nz[0][0],nz[-1][0]),
          "line:",nz if len(nz)<=10 else "end coefficients "+str((nz[0][1],nz[-1][1])))

m, s = (2,3,5), (1,3,3)
a = tuple(v-w for v,w in zip(s,m))
# With these a, all degrees are equal. Both fixed v exponents are -2.
p = ferrers_line(m,m)
out = Counter()
for d,h in enumerate(p):
    if h and d >= max(s) and 0 <= d-2 <= min(s[1:]):
        weight = h * prod(comb(d,r) for r in s) * comb(s[1],d-2)*comb(s[2],d-2)
        print("contributing d:",d,"H:",h,"weight before v0 binomial:",weight)
        for j in range(s[0]+1):
            out[j-d] += weight*comb(s[0],j)
print("actual collision slice: m,a,s,b1,b2 =",m,a,s,-2,-2,
      "v0 coefficients:",sorted(out.items()))
```
