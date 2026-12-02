```python
from functools import cache
from itertools import product
from math import comb, gcd, isfinite
from collections import Counter
import numpy as np
from sympy import Poly, Symbol

@cache
def gauss(n,k,q):
    if k < 0 or k > n: return 0
    if q == 1: return comb(n,k)
    k = min(k,n-k)
    v = 1
    for i in range(1,k+1):
        v = v*(q**(n-k+i)-1)//(q**i-1)
    return v

@cache
def weight(j):
    return tuple((-1)**i*comb(j-i,i) for i in range(j//2+1))

def assemble(rows,r,dual):
    out = [0]*((r-dual)//2+1)
    for l,row in enumerate(rows[:r]):
        gap = r-l
        w = weight(gap-dual)
        for i,a in enumerate(row):
            a = a if gap%2 else -a
            for j,b in enumerate(w):
                out[i+j] += a*b
    return tuple(out)

def pair_engine(q,s,R):
    @cache
    def rows(a,b):
        hi = min(R,a+b)
        B = [[0]*(l//2+1) for l in range(hi)]
        for i in range(min(a,hi-1)+1):
            u = gauss(a,i,q)
            for j in range(min(b,hi-1-i)+1):
                c = u*gauss(b,j,s)
                v = B[i+j]
                for h,x in enumerate(F(i,j)): v[h] += c*x
        return B
    @cache
    def F(a,b):
        if not (a or b): return (1,)
        return assemble(rows(a,b),a+b,0)
    def H(a,b,r):
        assert r <= min(R,a+b)
        return assemble(rows(a,b),r,1)
    return H

z = Symbol("z")
methods = Counter()

def exact_test(g):
    d = len(g)-1
    assert min(g) > 0
    if all(b*b > 4*a*c for a,b,c in zip(g,g[1:],g[2:])):
        methods["Kurtz"] += 1
        return d
    h = (g[0].bit_length()-g[-1].bit_length())//d
    G = [a << (i*h if h>=0 else (i-d)*h) for i,a in enumerate(g)]
    scale = max(G)
    v = [a/scale for a in G[::-1]]
    if min(v)>0:
        rr = np.roots(v)
        if all(isfinite(x.real) and x.real<0 for x in rr):
            t = sorted(-float(x.real) for x in rr)
            good = True
            for i,(l,r) in enumerate(zip(t,t[1:]),1):
                n,b = ((l+r)/2).as_integer_ratio()
                acc,pb = G[-1],1
                for a in G[-2::-1]:
                    pb *= b
                    acc = -acc*n+a*pb
                if (-1)**i*acc <= 0:
                    good = False
                    break
            if good:
                methods["rational separators"] += 1
                return d
    methods["exact isolation"] += 1
    c = gcd(*g)
    p = Poly.from_list([a//c for a in g[::-1]],z)
    return sum(m for _,m in p.intervals(sup=0))

def D(g):
    a,b,c = g
    return b*b-4*a*c

assert pair_engine(2,2,6)(4,4,6) == (12096,188728,226169)
assert D(pair_engine(2,1,6)(5,1,6)) == 111394816

# q=1 denotes a free block, not a purported field. In the hyperplane
# experiment its rank is the number of generic points before truncation.
pairs = [(2,1),(3,1),(16,1),(256,1),(2**32,1),
         (2,2),(3,2),(4,3),(8,2),(32,2),(256,2),(2**32,2),
         (16,16),(256,256),(2**32,2**32),(256,16),
         (65536,256),(2**32,65536),(3**12,2**14)]
total = 0
for q,s in pairs:
    R = 20 if max(q,s)<=256 else 16
    H = pair_engine(q,s,R)
    ncases = 0
    if s==1:
        cases = ((r-1,p,r) for r in range(5,R+1)
                 for p in [1,2,3,4,5,7,10,16,32,256,2**20])
    else:
        ranks = [2,3,4,5,6,7,8,9,10,12,16,20]
        cases = ((a,b,r) for a,b in product(ranks,repeat=2) if q!=s or a<=b
                 for r in range(5,min(R,a+b)+1))
    for a,b,r in cases:
        g = H(a,b,r)
        nroots = exact_test(g)
        if nroots != len(g)-1:
            print("COUNTEREXAMPLE block ranks/orders and cap",a,q,b,s,r,
                  "gamma",g,"nonpositive real roots counted with multiplicity",
                  nroots,flush=True)
            raise SystemExit
        ncases += 1
    total += ncases
    print("orders",q,s,"caps 5 through",R,"passed",ncases,flush=True)
print("total",total,"certificate methods",dict(methods))
```
