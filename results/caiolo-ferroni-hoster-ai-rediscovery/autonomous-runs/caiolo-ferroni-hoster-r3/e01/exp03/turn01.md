```python
from math import comb
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

def gaussian(n, t):
    rows = [[1]]
    for r in range(1, n + 1):
        p = rows[-1]
        rows.append([1] + [p[i-1] + t**i * p[i] for i in range(1, r)] + [1])
    return rows

def chow_gamma(m, q):
    # Theorem 4.1 grouped by penultimate flat, without normalization.
    A, B = gaussian(2, m), gaussian(7, q)
    mu = lambda a, b: m**(a*(a-1)//2) * q**(b*(b-1)//2)
    H = {}
    for a in range(3):
        for b in range(8):
            h = [mu(a, b)] + [0]*max(0, a+b-1)
            for i in range(a+1):
                for j in range(b+1):
                    d = a+b-i-j
                    if d < 2:
                        continue
                    w = A[a][i]*B[b][j]*mu(a-i, b-j)
                    for k, v in enumerate(H[i,j]):
                        for l in range(1, d):
                            h[k+l] += w*v
            H[a,b] = h
    h = H[2,7]
    rem, g = h[:], []
    for i in range(5):
        c = rem[i]
        g.append(c)
        for k in range(9-2*i):
            rem[i+k] -= c * comb(8-2*i, k)
    assert not any(rem) and g[0] == m*q**21
    return h, g

z = sp.Symbol("z")
def sturm(g):
    f = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    sf = f.sqf_part()
    seq = sf.sturm()
    left = [int(sp.sign(p.LC())) * (-1)**p.degree() for p in seq]
    right = [int(sp.sign(p.TC())) for p in seq]
    def variations(s):
        s = [a for a in s if a]
        return sum(a != b for a,b in zip(s,s[1:]))
    return sf.degree(), variations(left)-variations(right), left, right

qs = [2,3,4,5,7,8,9,13,16,25,32,49,64,127,256,1024,65536]
pairs = list(dict.fromkeys([(q**k,q) for k in range(1,9) for q in qs]
            + [(m,q) for m in [2,3,5,17,31,257,1000,10**9] for q in qs]))
hist = Counter()
for m,q in pairs:
    h,g = chow_gamma(m,q)
    d,n,left,right = sturm(g)
    hist[d,n] += 1
    if (m,q)==(2,2) or n<d:
        print("m,q =",m,q,"H ascending =",h,"gamma ascending =",g,
              "sqfree degree, negative roots =", (d,n),
              "Sturm signs at -infinity, 0 =",left,right,flush=True)
    if n < d:
        break
else:
    print("Sturm histogram (square-free degree, negative roots):",dict(hist),flush=True)

    # Seek a certificate on the entire parameter quadrant, not just the grid.
    R,u,v = ring("u,v",sp.ZZ)
    _,g = chow_gamma(2+u,2+v)
    e,d,c,b,a = g
    I = 12*a*e - 3*b*d + c**2
    J = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*b**2*e - 2*c**3
    tests = {"leading gamma coefficient":a,
             "27 times quartic discriminant":4*I**3-J**2}
    for i in range(1,4):
        tests[f"g{i}^2 - 4 g{i-1} g{i+1}"] = g[i]**2-4*g[i-1]*g[i+1]
    for name,p in tests.items():
        neg = [k for k,w in p.items() if w<0]
        print(name,": terms =",len(p),"degrees =",
              (max(k[0] for k in p),max(k[1] for k in p)),
              "negative coefficients =",len(neg),
              "constant =",p.get((0,0),0),"min stored coefficient =",min(p.values()))
```
