```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter

# Q^(-1) D = H*, where D_st=(-x)^d and Q_st=(-1)^d [d+1]_x
# on comparable flats. Strip the rank sign from the bottom row of Q^(-1).
def box(v, d):
    out = [0] * (len(v) + d - 1)
    for i, a in enumerate(v):
        for j in range(d):
            out[i+j] += a
    return out

supports = [(i, k-i) for k in range(7) for i in range(k+1)]

@cache
def basis(p):
    thin = [[1]]
    for k in range(1, 7):
        row = [0] * (k+1)
        for s in range(k):
            for l, z in enumerate(box(thin[s], k-s+1)):
                row[l] -= comb(k, s)*z
        thin.append(row)
    thick, result = {}, {}
    for i, j in supports:
        k = i+j
        h = [2**i * p**j * z for z in box(thin[k], 7-k)]
        if 1 <= k <= 5:
            row = [0] * (k+2)
            for u in range(i+1):
                for v in range(j+1):
                    s = u+v
                    c = comb(i,u)*comb(j,v)
                    for l, z in enumerate(box(thin[s], k-s+2)):
                        row[l] -= c * 2**u * p**v * z
                    if 0 < s < k:
                        for l, z in enumerate(box(thick[u,v], k-s+1)):
                            row[l] -= c*z
            thick[i,j] = row
            h = [a+b for a,b in zip(h, box(row, 6-k))]
        assert h == h[::-1] and len(h) == 7
        a = h[0]
        b = h[1]-6*a
        c = h[2]-15*a-4*b
        e = h[3]-20*a-6*b-2*c
        result[i,j] = (a,b,c,e)
    return result

@cache
def gamma(m,n,p):
    g = [0]*4
    for (i,j), col in basis(p).items():
        w = comb(m,i)*comb(n,j)
        for l in range(4):
            g[l] += w*col[l]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

# Newton coefficients on m=A+i, n=B+j, p=3+k.
# The total degree in (m,n) and the separate degree in p are both <= order.
def newton(A,B,order,func):
    by_p = {}
    for k in range(order+1):
        rows = [differences([func(gamma(A+i,B+j,3+k))
                             for j in range(order+1-i)])
                for i in range(order+1)]
        for j in range(order+1):
            col = differences([rows[i][j] for i in range(order+1-j)])
            for i,z in enumerate(col):
                by_p.setdefault((i,j), []).append(z)
    return {(i,j,k):z for (i,j), col in by_p.items()
            for k,z in enumerate(differences(col))}

g = gamma(1,6,3)
print("Example (1,6,3): gamma ascending, discriminant:", g, disc(g))
vectors = []
constants = []
for A in range(1,7):
    B = 7-A
    N = newton(A,B,24,disc)
    signs = Counter((z>0)-(z<0) for z in N.values())
    print("Disc anchor", (A,B), "constant", N[0,0,0],
          "Newton signs (-,0,+)", tuple(signs[s] for s in (-1,0,1)),
          "smallest positive", min((z for z in N.values() if z>0), default=None))
    C = [newton(A,B,6,lambda g,l=l:g[l]) for l in range(4)]
    vectors.extend(tuple(col[key] for col in C) for key in C[0])
    constants.append(gamma(A,B,3))

# Look for a smaller certificate: two common rational separators for all cubics.
vectors = set(vectors) - {(0,0,0,0)}
points = sorted({Fraction(i,j) for i in range(1,65) for j in range(1,65)},
                key=lambda f:(f.numerator+f.denominator,f.denominator))
def value(g,f):
    a,b,c,d = g
    u,v = f.numerator,f.denominator
    return a*v**3-b*u*v*v+c*u*u*v-d*u**3
def cert(f,sign):
    return (all(sign*value(g,f)>0 for g in constants)
            and all(sign*value(g,f)>=0 for g in vectors))
first = next((f for f in points if cert(f,-1)),None)
second = next((f for f in points if first and f>first and cert(f,1)),None)
print("Common separators (arguments are negative):", first, second)
print("Endpoint Newton minima (constant, cubic):",
      min(g[0] for g in vectors), min(g[3] for g in vectors))
if second:
    for f,sign in ((first,-1),(second,1)):
        print("Separator", -f, "minimum signed scaled anchor value",
              min(sign*value(g,f) for g in constants),
              "minimum signed scaled nonzero-vector value",
              min(sign*value(g,f) for g in vectors))
bad = [(args,g,disc(g)) for args in
       ((m,n,p) for m in range(1,26) for n in range(1,26) if m+n>=7
        for p in (3,4,8,27,100,10**6))
       if disc(g:=gamma(*args))<0]
print("Direct negative discriminants:", len(bad), bad[:1])
```
