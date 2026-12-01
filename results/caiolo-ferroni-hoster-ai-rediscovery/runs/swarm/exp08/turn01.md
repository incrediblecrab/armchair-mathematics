```python
from math import comb, gcd
from fractions import Fraction
from functools import cache

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def lin(terms, degree):
    out = [0] * (degree + 1)
    for scale, poly in terms:
        for i, v in enumerate(poly):
            out[i] += scale * v
    return tuple(out)

@cache
def L(m):
    # Gamma polynomial of 1+x+...+x^m.
    return tuple((-1)**j * C(m-j, j) for j in range(m//2+1))

@cache
def LB(m, j):
    a, b = L(m), B(j)
    out = [0] * (len(a)+len(b)-1)
    for i, u in enumerate(a):
        for s, v in enumerate(b):
            out[i+s] += u*v
    return tuple(out)

def aug_uniform(r, n):
    return lin((((-1)**(r-j-1)*C(n,j), LB(r-j,j))
                for j in range(r)), r//2)

@cache
def B(j):
    return aug_uniform(j,j) if j else (1,)

def deltaU(k, n, a):
    # a-th forward difference in n of gamma(H*_{U_{k+1,n}}).
    return lin((((-1)**(k-j)*C(n,j-a), LB(k-j,j))
                for j in range(a,k+1)), k//2)

def correction(k):
    # F*_{U_{k-1,k} direct sum one coloop} - k F*_{Boolean(k)}, in gamma.
    return lin([(1,aug_uniform(k,k+1)), (1,aug_uniform(k-1,k)),
                (-k,B(k-1)), (-k,B(k))], k//2)

def gamma(k,p,q,h):
    return lin([(1,deltaU(k,p+q,0)), (-1,deltaU(k,p,0)),
                (q*h,correction(k))], k//2)

def expand(k,g):
    return tuple(sum(v*C(k-2*j,i-j) for j,v in enumerate(g))
                 for i in range(k+1))

def cone(k):
    # Expand in binom(q,i) and binom(p-p0,a). Only i=1 gets a
    # correction. At maximum density, k*hmax = binom(p-1,k-1).
    p0 = max(17,k+1)
    base = [deltaU(k,p0,j) for j in range(1,k+1)]
    D = correction(k)
    full = [lin([(k,v),(C(p0-1,k-j),D)], k//2)
            for j,v in enumerate(base,1)]
    return base+full

def ev(poly,n,d):
    v, power = poly[-1], 1
    for a in reversed(poly[:-1]):
        power *= d
        v = n*v + a*power
    return v

def separators(k, polynomials):
    deg = k//2
    assert all(len(f)==deg+1 and f[0]>0 and f[-1]>0 for f in polynomials)
    out = []
    for e in range(-2*k-4,2*k+5):
        for m in range(32,64):
            n, d = -(m << max(0,e)), 32 << max(0,-e)
            g = gcd(n,d)
            n, d = n//g, d//g
            sign = (-1)**(len(out)+1)
            if all(sign*ev(f,n,d)>0 for f in polynomials):
                out.append(Fraction(n,d))
                if len(out)==deg:
                    return out
    return out

assert B(2)==(1,1) and expand(2,deltaU(2,4,0))==(3,11,3)
for k in range(5,33):
    polynomials = cone(k)
    sep = separators(k,polynomials)
    print("k",k,"common negative sign changes",len(sep),"/",k//2,
          "points="+str([str(v) for v in sep]) if k in (5,6,12) else "",
          flush=True)
    if k==5:
        p,q=17,2
        hmax=C(p,k)//p
        g0,g1=gamma(k,p,q,0),gamma(k,p,q,1)
        slope=tuple(b-a for a,b in zip(g0,g1))
        def disc(h):
            a,b,c=(v+h*w for v,w in zip(g0,slope))
            return b*b-4*a*c
        A=(disc(2)-2*disc(1)+disc(0))//2
        b=disc(1)-disc(0)-A
        candidates={1,hmax}
        if A>0:
            s=(-b)//(2*A)
            candidates.update(i for i in (s,s+1) if 1<=i<=hmax)
        print("p,q,hmax",p,q,hmax,"gamma intercept/slope",g0,slope,
              "disc coeffs ascending",(disc(0),b,A),
              "minimum (disc,h)",min((disc(i),i) for i in candidates),
              "H at hmax ascending",expand(k,gamma(k,p,q,hmax)),flush=True)
```

