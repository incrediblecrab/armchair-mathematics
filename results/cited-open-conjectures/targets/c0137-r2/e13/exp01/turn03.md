```python
from itertools import product
from collections import Counter
from functools import cache, reduce
from math import gcd, comb
import sympy as sp

x = sp.symbols("x")
orders = (1, 2, 3, 4, 6)
mods = {k: sp.cyclotomic_poly(k, x, polys=True) for k in orders}

@cache
def col(k,j):
    r = sp.Poly(x**j,x).rem(mods[k])
    return tuple(int(r.nth(i)) for i in range(mods[k].degree()))

def ringvals(t):
    return [(a,b) for a,b in product(range(-2,3),repeat=2)
            if 0 < a*a+t*a*b+b*b <= 4]
V = {1:[(1,),(2,)], 2:[(1,),(2,)], 3:ringvals(-1), 4:ringvals(0), 6:ringvals(1)}

# For |z|<=1/2 the Mobius product for Phi_n(z) has absolute argument
# <= sum_d asin(2^-d) <= (pi/3) sum_d 2^-d = pi/3, hence Re Phi_n>0.
# Write r_1,...,r_4 for the four conjugate-pair radii of a possible F.
# prod(2r_i)=16 and 2r_i>1, so sum(2r_i-1)<15. Thus |c_7|<19.
# With one quadratic node missing, fixing c_7 completes the CRT system.
def outside_half(c):
    # Schur recursion for (2z)^8 F(1/(2z)), descending coefficients.
    a = [v << (8-i) for i,v in enumerate(c)]
    while len(a)>1:
        u,v = a[0],a[-1]
        if abs(u)<=abs(v):
            return False
        a = [u*a[i]-v*a[-1-i] for i in range(len(a)-1)]
        g = reduce(gcd,a)
        a = [v//g for v in a]
    return True

@cache
def algebraic_tests(c):
    f = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    if f.count_roots(-sp.oo,sp.oo):
        return "real_root"
    if not f.is_irreducible:
        return "reducible"
    return "survives"

def enumerate_node(bad):
    good = tuple(k for k in orders if k!=bad)
    flat = lambda j: tuple(v for k in good for v in col(k,j))
    size = len(flat(0))
    M = sp.Matrix.hstack(*(sp.Matrix(flat(j)) for j in range(1,size+1)))
    inv = M.inv()
    den = int(sp.ilcm(*(a.q for a in inv)))
    rows = [tuple(int(den*v) for v in inv.row(i)) for i in range(size)]
    base = tuple(a+b for a,b in zip(flat(0),flat(8)))
    slope = flat(7)
    def transform(v):
        return tuple(sum(a*b for a,b in zip(row,v)) for row in rows)
    d = transform(slope)
    cnt = Counter()
    found = set()
    for vals in product(*(V[k] for k in good)):
        if 1 in good and 2 in good and vals[0]!=vals[1]:
            continue
        target = sum(vals,())
        t = transform(tuple(a-b for a,b in zip(target,base)))
        for c7 in (range(-18,19) if size==6 else (0,)):
            cnt["systems"] += 1
            v = tuple(a-c7*b for a,b in zip(t,d))
            if any(a%den for a in v):
                continue
            c = (1,)+tuple(a//den for a in v)+((c7,) if size==6 else ())+ (1,)
            cnt["integral"] += 1
            if c==c[::-1] or abs(c[7])>18 or not outside_half(c):
                continue
            cnt["nonreciprocal_outside_half"] += 1
            status = algebraic_tests(c)
            cnt[status] += 1
            if status=="survives":
                assert all(tuple(sum(c[j]*col(k,j)[i] for j in range(9))
                                 for i in range(len(col(k,0))))==z for k,z in zip(good,vals))
                found.add(c)
    return found,dict(cnt)

by_node = {}
for k in orders:
    by_node[k],counts = enumerate_node(k)
    print("exceptional order",k,counts,flush=True)
allF = set.union(*by_node.values())
print("distinct candidates before exceptional-node divisibility:",len(allF))
print("number of admissible exceptional nodes per candidate:",
      dict(sorted(Counter(sum(c in fs for fs in by_node.values()) for c in allF).items())))

def graeffe(c):
    return tuple(sum((-1)**i*c[i]*c[2*k-i]
                     for i in range(max(0,2*k-8),min(8,2*k)+1)) for k in range(9))

# Certify a uniform lower bound for these candidates themselves, without
# assuming a general lower bound on nonreciprocal Mahler measures.
hist = Counter()
for c in allF:
    for s in range(9):
        if any(abs(a)*10**(1<<s)>comb(8,k)*13**(1<<s) for k,a in enumerate(c)):
            hist[s] += 1
            break
        c = graeffe(c)
    else:
        hist["uncertified"] += 1
print("first Graeffe level certifying M>13/10:",dict(hist))
```
