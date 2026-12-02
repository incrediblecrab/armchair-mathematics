```python
from functools import cache
from sympy import ZZ, Poly, Rational, symbols
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
types = sorted(((i,j) for i in range(5) for j in range(5) if i+j < 6),
               key=sum, reverse=True)

def gaussians(t):
    g = {(0,0): 1}
    for n in range(1,5):
        for k in range(n+1):
            g[n,k] = g.get((n-1,k-1),0) + t**k*g.get((n-1,k),0)
    return g

def compute(q,s):
    g, f = gaussians(q), gaussians(s)

    @cache
    def reduced(m,n,d):
        # Below interval rank d, chi^rev agrees with the untruncated
        # product of (1-q^k*x) and (1-s^k*x), even for the new top.
        c1, c2 = 0, 0
        for t in [q**k for k in range(m)] + [s**k for k in range(n)]:
            c2, c1 = c2-t*c1, c1-t
        prefix = (1, 1+c1, 1+c1+c2)
        return tuple((-1)**(d+1)*prefix[k] if k < d else 0 for k in range(3))

    H = {}
    for i,j in types:
        # The new top is a single flat of relative rank 6-i-j.
        h = list(reduced(4-i,4-j,6-i-j))
        for (a,b), upper in H.items():
            if a < i or b < j:
                continue
            d = a+b-i-j
            w = reduced(a-i,b-j,d)
            count = g[4-i,a-i]*f[4-j,b-j]
            for k in range(3):
                h[k] += count*sum(w[t]*upper[k-t] for t in range(k+1))
        H[i,j] = tuple(h)
    h0,h1,h2 = H[0,0]
    A,B,C = h0,h1-5*h0,h2-3*h1+5*h0
    return A,B,C,B*B-4*A*C

def value(p,q,s):
    return sum(int(c)*q**i*s**j for (i,j),c in p.items())

P = compute(u,v)
assert all(all(p.get((j,i),0) == c for (i,j),c in p.items()) for p in P)
print("Proper types:",len(types))
for q,s in [(2,2),(2,3),(3,3),(2,256),(11,11)]:
    result = tuple(value(p,q,s) for p in P)
    assert result == compute(q,s)
    print("(q,s,A,B,C,D):",(q,s,*result))

for label, polys in [("q=u,s=v",P),
                     ("q=2+u,s=2+v",compute(2+u,2+v)),
                     ("q=2+u,s=2+u+v",compute(2+u,2+u+v))]:
    print(label)
    for name,p in zip("ABCD",polys):
        cs = list(map(int,p.values()))
        print(name, "bidegree",tuple(max(m[k] for m in p) for k in (0,1)),
              "terms",len(cs),"negative",sum(c<0 for c in cs),
              "min_nonzero",min(cs),"constant",int(p.get((0,0),0)))
    if all(all(c >= 0 for c in p.values()) for p in polys):
        print("Coefficientwise positivity certificate on this domain.")
        break
else:
    z = symbols("s")
    for q in (2,3,4,5,7,8,9,16,31,64,127,1024):
        coeffs = {}
        for (i,j),c in P[-1].items():
            coeffs[j,] = coeffs.get((j,),0) + int(c)*q**i
        Dq = Poly.from_dict(coeffs,z)
        print("q",q,"D(2)",Dq.eval(2),"root intervals s>=2",
              Dq.intervals(inf=2,eps=Rational(1,1000)))
```
