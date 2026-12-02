```python
from itertools import product
from math import comb, prod
from fractions import Fraction
from functools import lru_cache

# A flag is indexed by the successive positive rank increments of its flats.
ranks = [tuple(j+1 for j in range(6) if mask & (1 << j)) for mask in range(64)]
comp = [tuple(v-u for u,v in zip((0,)+s,s)) for s in ranks]
index = {c:i for i,c in enumerate(comp)}
splits = [[(index[tuple(v for v in u if v)],
            index[tuple(a-v for a,v in zip(c,u) if a>v)])
           for u in product(*(range(a+1) for a in c))] for c in comp]
unit = (1,)+(0,)*63

def multiply(A,B):
    return tuple(sum(A[i]*B[j] for i,j in pairs) for pairs in splits)

@lru_cache(None)
def uniform(h,n):
    out = []
    for s in ranks:
        if s and s[-1]>h:
            out.append(0)
        else:
            out.append(prod(comb(n-i,j-i) for i,j in zip((0,)+s,s) if j<h))
    return tuple(out)

def truncate(A,h):
    return tuple(A[i] if not s or s[-1]<h else
                 A[index[comp[i][:-1]]] if s[-1]==h else 0
                 for i,s in enumerate(ranks))

def gamma(A):
    b = list(A)
    for i in range(6):
        for m in range(64):
            if m & (1<<i):
                b[m] -= b[m^(1<<i)]
    g = [0]*4
    for s in range(32):
        if not (s & (s<<1)):
            g[s.bit_count()] += b[63^s]
    return tuple(g)

def two(m,n):
    return gamma(multiply(uniform(3,m),uniform(5,n)))

def four(a,b,c,d):
    L = truncate(multiply(uniform(3,a),uniform(2,b)),4)
    R = truncate(multiply(uniform(3,c),uniform(3,d)),5)
    return gamma(multiply(L,R))

def power(A,k):
    V=unit
    while k:
        if k&1:
            V=multiply(V,A)
        k//=2
        if k:
            A=multiply(A,A)
    return V

@lru_cache(None)
def cluster(m,n):
    return truncate(power(uniform(2,n),m),4)

def repeated(k,m,n):
    return gamma(power(cluster(m,n),k))

# Coefficients in prod_i binom(parameter_i-base_i, index_i).
def newton(fun,base,deg):
    grid=list(product(*(range(d+1) for d in deg)))
    N={u:fun(*(x+t for x,t in zip(base,u))) for u in grid}
    for i,d in enumerate(deg):
        for order in range(1,d+1):
            for u in reversed(grid):
                if u[i]>=order:
                    v=u[:i]+(u[i]-1,)+u[i+1:]
                    N[u]=tuple(a-b for a,b in zip(N[u],N[v]))
    return N

def value(N,x):
    return tuple(sum(g[j]*prod(comb(t,i) for t,i in zip(x,u))
                     for u,g in N.items()) for j in range(4))

def disc(g):
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def forms(g):
    a,b,c,d=g
    return (d, a-b+c-d, -512*a+64*b-8*c+d, a)

def stats(v):
    nz=[a for a in v if a]
    return (len(nz),sum(a<0 for a in nz),min(nz),max(nz),v[0])

for name,fun,base,deg in [
    ('two',two,(4,6),(2,4)), ('four',four,(3,2,3,3),(2,1,2,2)),
    ('repeated',repeated,(2,2,2),(6,6,6))]:
    N=newton(fun,base,deg)
    for p in (tuple(9+i for i in range(len(base))), tuple(15-2*i for i in range(len(base)))):
        assert value(N,p)==fun(*(x+t for x,t in zip(base,p)))
    print(name,'base',base,'degrees',deg,'gamma(base)',next(iter(N.values())),flush=True)
    F=list(zip(*(forms(g) for g in N.values())))
    print('Newton stats (nonzero, negative, min nonzero, max, constant) for '
          'g3, Gamma(-1), -512 Gamma(-1/8), g0:',[stats(v) for v in F],flush=True)
    if any(min(v)<0 for v in F):
        qs=sorted({Fraction(-p,s) for p in range(1,33) for s in range(1,33)})
        sep={1:[], -1:[]}
        for q in qs:
            p,s=q.numerator,q.denominator
            v=[a*s**3+b*p*s*s+c*p*p*s+d*p**3 for a,b,c,d in N.values()]
            for sign in sep:
                if sign*v[0]>0 and all(sign*w>=0 for w in v):
                    sep[sign].append(q)
        pairs=[(p,q) for p in sep[1] for q in sep[-1] if p<q]
        print('alternative coefficientwise separators:',min(pairs,key=lambda z:sum(
            abs(x.numerator)+x.denominator for x in z)) if pairs else None,flush=True)
    if name=='repeated':
        for pt in [(2,2,2),(2,3,5),(3,4,7),(10,20,30)]:
            v=value(N,tuple(x-b for x,b in zip(pt,base)))
            print('cluster example',pt,'gamma',v,'discriminant',disc(v))
```
