```python
import sympy as s
from sympy.polys.rings import ring
from math import gcd
from functools import reduce
from itertools import product
from random import Random
from collections import Counter

# Proof diagnostic: a preservation theorem for all homogeneous stable inputs
# must work on products of nonnegative linear forms. Test symmetric products
# too, distinguishing them from actual tree enumerators.
R,t = ring("t",s.ZZ)
T = s.Symbol("t")
rng = Random(5102)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = reduce(gcd,a,0)
    return [v//g for v in a]

def negrem(a,b):
    a = a[:]
    while len(a)>=len(b):
        off = len(a)-len(b)
        g = gcd(a[-1],b[-1])
        u,v = abs(b[-1])//g, a[-1] * (1 if b[-1]>0 else -1)//g
        a = [u*w for w in a]
        for j,c in enumerate(b):
            a[j+off] -= v*c
        a = prim(a)
    return [-w for w in a]

def count(h):
    a = prim([int(h.get((i,),0)) for i in range(h.degree()+1)])
    b = prim([i*a[i] for i in range(1,len(a))])
    deg = len(a)-1
    seq = [a]
    while b:
        seq.append(b)
        a,b = b,negrem(a,b)
    def var(signs):
        return sum((u>0)!=(v>0) for u,v in zip(signs,signs[1:]))
    lo = var([g[-1]*(-1)**(len(g)-1) for g in seq])
    hi = var([g[-1] for g in seq])
    return deg-(len(seq[-1])-1),lo,hi

def residual(factors,odd,z):
    # X=1, Y=t, Z=z. L^2*T_pair(q)/q has the same nonreal
    # zeros as T_pair(q), since q and L have only real zeros.
    a,b = z.as_numer_denom()
    x,y,v = R(int(b)),int(b)*t,R(int(a))
    ls = [i*x+j*y+k*v for (i,j,k),m in factors]
    if not all(ls):
        return None
    L = reduce(lambda u,v:u*v,ls,R.one)
    H,K = x*y+x*v+y*v,x*y*v
    V,C = ((3*x+y+v,2*x*(y+v)) if odd else (y+v,2*y*v))
    B = R.zero
    E = R.zero
    W = R.zero
    for (abc,m),ell in zip(factors,ls):
        N = L.exquo(ell)
        dN = sum(abc)*N
        B += m*dN
        E += m*dN**2
        W += m*N*(abc[0]*y*v+abc[1]*x*v+abc[2]*x*y)
    return V*L**2+(2*H+C)*L*B-L*W+2*K*(B**2-E)

def canon(factors):
    d = Counter()
    for abc,m in factors:
        g = reduce(gcd,abc)
        d[tuple(i//g for i in abc)] += m
    return tuple(sorted(d.items()))

def symmetric(f):
    return canon([((a,c,b),m) for (a,b,c),m in f])==f

profiles = set()
for a,b,c in [(0,1,2),(0,1,16),(1,0,1),(1,0,16),(1,1,16),
              (16,0,1),(16,1,2),(1,4,32)]:
    for m in (1,2,5,20,100):
        for other,k in [((0,1,1),1),((0,1,1),m),((32,1,1),2),((1,1,1),m)]:
            profiles.add(canon([((a,b,c),m),((a,c,b),m),(other,k)]))
for _ in range(750):
    f = []
    sym = rng.randrange(3)!=0
    for j in range(rng.choice((1,2,3))):
        abc = tuple(rng.choice((0,1,2,5,15,64)) for _ in range(3))
        if not any(abc):
            abc = (0,1,1)
        m = rng.choice((1,2,3,7,30,125))
        f.append((abc,m))
        if sym and abc[1]!=abc[2]:
            f.append(((abc[0],abc[2],abc[1]),m))
    if len(canon(f))<=4:
        profiles.add(canon(f))

zs = list(map(s.Rational,(-31,-7,-2,-1,1,3,12))) + [
    s.Rational(-1,7),s.Rational(-2,3),s.Rational(1,8)]
stats = Counter()
first = {}
for f in sorted(profiles,key=lambda f:(sum(m for abc,m in f),len(f),f)):
    sym = symmetric(f)
    for odd in (0,1):
        key = (sym,odd)
        if key in first:
            continue
        for z in zs:
            h = residual(f,odd,z)
            if not h:
                continue
            d,lo,hi = count(h)
            stats[key] += 1
            if lo-hi<d:
                first[key] = (f,z)
                g = s.Poly(h.as_expr().subs({s.Symbol("t"):T}),T).sqf_part()
                assert g.degree()==d and g.count_roots(-s.oo,s.oo)==lo-hi
                print("OBSTRUCTION FOR GENERAL OPERATOR, not a tree counterexample:",
                      "symmetric",sym,"odd",odd,"linear forms and powers",f,
                      "z",z,"residual square-free factors",s.factor_list(g.as_expr()),
                      "square-free degree, variations",d,lo,hi,flush=True)
                break
print("Profiles in test pool:",len(profiles),"exact sampled pencils by (symmetric,odd):",dict(stats))
print("Obstruction classes:",list(first))
```
