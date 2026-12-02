```python
from functools import cache
from math import comb, gcd
import sympy as s

q, m = s.symbols("q m")
Z = s.Poly(0, q, domain=s.ZZ)
I = Z + 1
Q = s.Poly(q, q, domain=s.ZZ)

@cache
def G(d, j):
    if j < 0 or j > d:
        return Z
    if j == 0:
        return I
    return G(d-1, j-1) + Q**j * G(d-1, j)

P = [[I]]
def chow(d, counts):
    h = [Z]*d + [(-1)**d * I]
    for j in range(1, d+1):
        w = (-1)**(j+1) * counts[j]
        for k, c in enumerate(P[d-j]):
            term = w*c
            for i in range(j+1):
                h[k+i] += term
    assert h[d] == Z and h[:d] == h[:d][::-1]
    return h[:d]

for d in range(1, 7):
    P.append(chow(d, [G(d,j) for j in range(d+1)]))

def gamma(M):
    counts = [G(7,j)-G(5,j)-(Q+1-M)*(G(6,j)-G(5,j)) for j in range(8)]
    h = chow(7, counts)
    g = []
    for i in range(4):
        g.append(h[i])
        for k in range(7-2*i):
            h[i+k] -= comb(6-2*i,k)*g[-1]
    assert all(c == Z for c in h)
    return g

g2, g3, gtop = gamma(2*I), gamma(3*I), gamma(Q+1)
dg = [v-u for u,v in zip(g2,g3)]
assert all(b == a+(Q-1)*v for a,b,v in zip(g2,gtop,dg))

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def mul(*args):
    out = [I]
    for v in args:
        t = [Z]*(len(out)+len(v)-1)
        for i,a in enumerate(out):
            for j,b in enumerate(v):
                t[i+j] += a*b
        out = t
    return out

def quartic(L, R):
    d,c,b,a = zip(L,R)
    terms = [(1,mul(b,b,c,c)), (-4,mul(a,c,c,c)), (-4,mul(b,b,b,d)),
             (-27,mul(a,a,d,d)), (18,mul(a,b,c,d))]
    return [sum((k*f[i] for k,f in terms),Z) for i in range(5)]

def stats(f):
    v = f.shift(2).all_coeffs()
    return (f.degree(), sum(c < 0 for c in map(int,v)), sum(c == 0 for c in v), min(v))

print("Stats: (degree in q, negative coefficients, zero coefficients, minimum coefficient) after q=2+s")
print("gamma at m=2:", [stats(f) for f in g2])
print("gamma at m=q+1:", [stats(f) for f in gtop])
for name,R in [("m=2+z",dg), ("m=(2+(q+1)z)/(1+z), clear denominator",gtop)]:
    D = quartic(g2,R)
    assert D[0] == disc(g2) and D[4] == disc(R)
    print("discriminant in ascending z powers,",name,":", [stats(f) for f in D])
    print("coefficients at q=2:", [f.eval(2) for f in D])

print("Fixed-m asymptotics: [(degree,leading coefficient) at m=2 and for slope in m]")
print([((a.degree(),a.LC()),(b.degree(),b.LC())) for a,b in zip(g2,dg)])
for n in [2,3,4,8,31,256]:
    gg = [a.eval(n)+(m-2)*b.eval(n) for a,b in zip(g2,dg)]
    D = s.Poly(disc(gg),m)
    print("q", n, "discriminant roots in admissible real segment:",
          D.intervals(inf=2,sup=n+1), "sign at m=2:", s.sign(D.eval(2)))
    if n==2:
        print("gamma as function of m:",gg)
        vals = [int(f.subs(m,2)) for f in gg]
        k = gcd(*vals)
        print("(q,m)=(2,2): content, primitive gamma ascending, primitive discriminant:",
              k,[v//k for v in vals],disc([v//k for v in vals]))
```
