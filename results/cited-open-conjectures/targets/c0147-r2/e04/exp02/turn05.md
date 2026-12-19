```python
from collections import Counter, defaultdict
from math import comb
import sympy as S

q, z = S.symbols("q z")
L = 10000

def binmul(f, h):
    out = f.copy()
    for e, c in f.items():
        out[e+h] -= c
    return Counter({e:c for e,c in out.items() if c})

def residual(terms, den):
    m = max(len(ds) for _,_,ds in terms)
    f = Counter()
    for sign, shift, ds in terms:
        g = Counter({shift:sign})
        for d in ds+[1]*(m-len(ds)):
            g = binmul(g,d)
        f.update(g)
    f = Counter({e:c for e,c in f.items() if c})
    if den:
        orig, g = f.copy(), Counter()
        while f:
            e = max(f)
            assert e > -L//2 and (e+L//2)//L >= (den+L//2)//L
            c = -f.pop(e)
            g[e-den] += c
            f[e-den] -= c
            if not f[e-den]:
                del f[e-den]
        assert binmul(g,den) == orig
        f,m = g,m-1
    return [((e+L//2)//L, e-L*((e+L//2)//L), c) for e,c in f.items()], m

def expand(name, terms, den, cutoff):
    T,m = residual(terms,den)
    A = max(a for a,b,c in T)
    bmin = min(b for a,b,c in T)
    print(name, "factorization of q^%d times the residual numerator:" % -bmin,
          S.factor(sum(c*q**(b-bmin)*z**a for a,b,c in T)))

    # At p=p0+u put Z=q^u and H=[u]_q, so Z+(1-q)H=1.
    # Lift each Z^a to total degree A in Z and 1-Z, stopping each path
    # after m factors of 1-Z. Divide the resulting identity by (1-q)^m.
    for p0 in (cutoff, cutoff+8, cutoff+24):
        acc = defaultdict(Counter)
        for a,b,c in T:
            d = p0*a+b
            assert d>=0
            for j in range(min(m-1,A-a)+1):
                acc[A-j,j][d] += c*comb(A-a,j)
            for t in range(m,A-a+1):
                acc[a+t-m,m][d] += c*comb(t-1,m-1)
        polys = {}
        for (i,j),f in acc.items():
            f = {d:c for d,c in f.items() if c}
            if not f:
                continue
            g = [f.get(d,0) for d in range(max(f)+1)]
            for _ in range(m-j):
                for h in range(1,len(g)):
                    g[h] += g[h-1]
                assert g.pop()==0
            polys[i,j] = g
        bad = [(i,j,d,c) for (i,j),g in polys.items()
               for d,c in enumerate(g) if c<0]
        print("p0, nonzero Z^i H^j blocks, negative coefficients, first negative:",
              p0, len(polys), len(bad), bad[:1])
        if not bad:
            print("positive-block certificate (i,j,positive-count,min-positive,max):",
                  [(i,j,sum(c>0 for c in g),min(c for c in g if c>0),max(g))
                   for (i,j),g in sorted(polys.items())])
            break

p=L
expand("near (p+2,p,2,1)",[
    (-1,p-1,[p+1,p+3,2*p-2,3*p-1,3*p+1,4*p+2]),
    (1,0,[p-2,p+1,2*p-1,2*p+2,3*p,3*p+1,4*p+2]),
    (1,p-2,[p,p+2,p+3,3*p-1,4*p,4*p+2]),
    (1,p-1,[p,p+3,2*p-2,2*p+1,3*p+1,5*p+1])
],3*p-1,7)
expand("far (p,3,3,2,1)",[
    (-1,0,[4,4,8,p+6,p+10,p+14]),
    (1,2,[3,4,7,p+4,p+10,p+14]),
    (1,1,[3,5,8,p+6,p+8,p+14]),
    (1,0,[4,5,9,p+6,p+10,p+12])
],None,17)
```
