```python
from functools import cache
from math import comb
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, s, q = ring("s,q", ZZ)
one, zero = R.one, R.zero

@cache
def gb(field, n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    z = q if field == "q" else s
    return gb(field,n-1,k-1) + z**k*gb(field,n-1,k)

def solve(r, terms, source=True):
    # First three coefficients suffice since the bottom polynomial is palindromic of degree 5.
    p = [one if source and r == i else zero for i in range(3)]
    for j,w,h in terms:
        a = (-1)**(j+1)*w
        for i in range(3):
            p[i] += a*sum(h[max(0,i-j):i+1], zero)
    return tuple(p)

@cache
def pg(r):
    return solve(r, ((j,gb("q",r,j),pg(r-j)) for j in range(1,r+1)))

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
    a,b,p = h
    return a, b-5*a, p-3*b+5*a

def mixed(g,h):
    return g[1]*h[1]-2*(g[0]*h[2]+g[2]*h[0])

@cache
def shifted_s(i):
    return tuple(comb(i,j)*2**(i-j) for j in range(i+1))

def shift_stats(p, m, diagonal):
    # Exact coefficients at s=2+S, q=s^m+Q (Q=0 in the diagonal case).
    u = {}
    for (i,j),v in p.items():
        for b in range(1 if diagonal else j+1):
            key = i+m*(j-b), b
            u[key] = u.get(key,0) + int(v)*comb(j,b)
    out = {}
    for (i,b),v in u.items():
        if v:
            for a,w in enumerate(shifted_s(i)):
                key = a,b
                out[key] = out.get(key,0) + v*w
    neg = [(key,v) for key,v in out.items() if v < 0]
    return (sum(v != 0 for v in out.values()), len(neg),
            out.get((0,0),0), min(neg,default=None))

def run():
    g = gamma(full(0))
    total, failed = 0, []
    counts = [0]*9
    constants = [None]*9
    print("order: full gamma, sparsest gamma, Delta_full, mixed, Delta_sparsest")
    for diag in (True,False):
        for c in range(1,6):
            for k in ([5-c] if diag else range(6-c)):
                v = gamma(slope(c,k,0))
                e = tuple(a+(q-2)**c*b for a,b in zip(g,v))
                polys = (*g,*e,mixed(g,g),mixed(g,e),mixed(e,e))
                m = 1 if diag else max(2,(5-k+c-1)//c)
                row = [shift_stats(p,m,diag) for p in polys]
                bad = [(i,z) for i,z in enumerate(row) if z[1] or z[2]<=0]
                if bad:
                    failed.append((diag,c,k,m,bad))
                for i,(n,_,a,_) in enumerate(row):
                    counts[i] += n
                    constants[i] = a if constants[i] is None else min(constants[i],a)
                print(("q=s" if diag else "q>=s^"+str(m)), (c,k),
                      "discriminant term counts:", tuple(z[0] for z in row[-3:]),
                      "neg counts:",tuple(z[1] for z in row[-3:]),flush=True)
                total += 1
    print("rows:",total,"; total nonzero coefficient counts:",counts)
    print("minimum constant in each column:",constants)
    print("failures (index is zero based):",failed)

run()
```
