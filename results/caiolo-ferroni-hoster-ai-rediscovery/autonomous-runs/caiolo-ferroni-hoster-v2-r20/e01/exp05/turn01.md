```python
from math import comb
from functools import cache
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
one, zero = R.one, R.zero
p, q = 2 + u, 2 + v

@cache
def gaussian(n, k, field):
    if k == 0 or k == n:
        return one
    z = (p, q)[field]
    return gaussian(n-1, k-1, field) + z**k * gaussian(n-1, k, field)

@cache
def reduced(i, j, gap):
    # The untruncated reversed characteristic polynomial on the quotient.
    rev = [one]
    for z, n in ((p, i), (q, j)):
        for k in range(n):
            t = z**k
            rev = [a - t*b for a, b in zip(rev + [zero], [zero] + rev)]
    # Truncation leaves coefficients below gap unchanged. The coefficient
    # at gap is determined by chi_rev(1)=0, so division needs only this prefix.
    acc = zero
    out = []
    for a in rev[:gap]:
        acc = acc + a
        out.append((-1)**(gap+1) * acc)
    return out

proper = sorted(((i,j) for i in range(5) for j in range(5) if i+j <= 6), key=sum)
H = {(0,0): [one]}
for c,d in proper[1:] + [(4,4)]:
    r = 7 if (c,d) == (4,4) else c+d
    h = [zero]*r
    for (a,b), lower in H.items():
        if a > c or b > d:
            continue
        mult = gaussian(c,a,0) * gaussian(d,b,1)
        gap = r-a-b
        kbar = reduced(c-a,d-b,gap)
        for k, s in enumerate(lower):
            m = mult*s
            for l,t in enumerate(kbar):
                h[k+l] = h[k+l] + m*t
    assert h == h[::-1]
    H[c,d] = h

h = H[4,4]
rem = h[:]
g = []
for k in range(4):
    a = rem[k]
    g.append(a)
    for j in range(7-2*k):
        rem[j+k] = rem[j+k] - a*comb(6-2*k,j)
assert not any(rem)
a,b,c,d = g  # ascending powers of the gamma variable
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def show(label, f):
    print(label, "degrees", tuple(max(m[i] for m in f) for i in range(2)),
          "terms", len(f), "negative coefficients", sum(t < 0 for t in f.values()),
          "constant", f.get((0,0),0))

def at(f, P, Q):
    return sum(t*(P-2)**i*(Q-2)**j for (i,j),t in f.items())

for k,f in enumerate(g):
    show("gamma"+str(k), f)
show("disc(2+u,2+v)", D)
assert all(D.get((j,i),0) == t for (i,j),t in D.items())
if any(t < 0 for t in D.values()):
    wedge = {}
    for (i,j),t in D.items():
        for k in range(j+1):
            m = (i+j-k,k)
            wedge[m] = wedge.get(m,0) + comb(j,k)*t
    show("disc(2+u,2+u+v)", {m:t for m,t in wedge.items() if t})
for P,Q in [(2,2),(2,3),(2,11)]:
    print("p,q",P,Q,"gamma",tuple(at(f,P,Q) for f in g),"disc",at(D,P,Q))
```
