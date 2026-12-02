```python
from functools import cache
from math import comb
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, s, q = ring("s,q", ZZ)
O, I = R.zero, R.one

@cache
def gb(z,n,k):
    if not 0 <= k <= n:
        return O
    if k in (0,n):
        return I
    return gb(z,n-1,k-1) + (q if z=="q" else s)**k * gb(z,n-1,k)

def solve(r,terms,source=True):
    # Truncate AH*=Z modulo x^3. Crucially Z has coefficient (-1)^r, not +1.
    p = [(-1)**r*I if source and i==r else O for i in range(3)]
    for j,w,h in terms:
        a = (-1)**(j+1)*w
        for i in range(3):
            p[i] = p[i] + a*sum(h[max(0,i-j):i+1],O)
    return tuple(p)

@cache
def pg(r):
    return solve(r,((j,gb("q",r,j),pg(r-j)) for j in range(1,r+1)))

@cache
def full(n):
    terms = [(e-n,gb("s",5-n,e-n),full(e)) for e in range(n+1,6)]
    terms += [(d+1-n,gb("q",5-n,d-n)*q**(5-d),pg(5-d)) for d in range(n,6)]
    return solve(6-n,terms)

@cache
def slope(c,k,n):
    terms = [(e-n,gb("s",k-n,e-n),slope(c,k,e)) for e in range(n+1,k+1)]
    terms += [(d+1-n,-gb("q",5-c-n,d-n)*q**(5-c-d),pg(5-d))
              for d in range(n,6-c)]
    return solve(6-n,terms,False)

def gamma(h):
    a,b,d = h
    return a,b-5*a,d-3*b+5*a

def mix(g,h):
    return g[1]*h[1]-2*(g[0]*h[2]+g[2]*h[0])

def at(p,S,Q):
    return sum(int(v)*S**i*Q**j for (i,j),v in p.items())

@cache
def translated(i):
    return tuple(comb(i,a)*2**(i-a) for a in range(i+1))

def stats(p,m,diag):
    # Substitute q=s on diagonal, else q=s^m+V; then s=2+U.
    u = {}
    for (i,j),v in p.items():
        for b in range(1 if diag else j+1):
            t = (i+m*(j-b),b)
            u[t] = u.get(t,0)+int(v)*comb(j,b)
    out = {}
    for (i,b),v in u.items():
        if v:
            for a,w in enumerate(translated(i)):
                t = (a,b)
                out[t] = out.get(t,0)+v*w
    coeffs = [z for z in out.values() if z]
    assert out.get((0,0),0) == at(p,2,2**m)
    neg = [(key,z) for key,z in out.items() if z<0]
    return len(coeffs),len(neg),out.get((0,0),0),min(neg,default=None)

g = gamma(full(0))
assert pg(1)==(I,O,O)
assert tuple(at(p,2,2) for p in g)==(32768,189376,124776)
assert at(mix(g,g),2,2)==19508629504

totals = [0]*9
min_constants = [None]*9
failures = []
for diag in (True,False):
    for c in range(1,6):
        for k in ([5-c] if diag else range(6-c)):
            v = gamma(slope(c,k,0))
            e = tuple(a+(q-2)**c*b for a,b in zip(g,v))
            P = (*g,*e,mix(g,g),mix(g,e),mix(e,e))
            m = 1 if diag else max(2,(5-k+c-1)//c)
            if (c,k)==(1,4):
                assert at(P[-1],2,4)==199108796502544384
            row = [stats(p,m,diag) for p in P]
            for i,(n,ng,const,worst) in enumerate(row):
                totals[i] += n
                min_constants[i] = const if min_constants[i] is None else min(min_constants[i],const)
                if ng or const<=0:
                    failures.append((diag,c,k,m,i,ng,worst,const))
            print("diag,c,k,m",diag,c,k,m,"D/mixed/D endpoint nonzeros:",
                  tuple(z[0] for z in row[-3:]),"negative counts:",
                  tuple(z[1] for z in row[-3:]))
print("nonzeros by column:",totals,"minimum constants:",min_constants)
print("failures:",failures)
```
