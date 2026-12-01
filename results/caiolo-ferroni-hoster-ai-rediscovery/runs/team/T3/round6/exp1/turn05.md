```python
from functools import cache
from math import comb, factorial
from sympy import symbols, expand, factor, Rational
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# Leading-order pencil at j/q^3 -> u, k/K -> theta.
R, q = ring("q", ZZ)

@cache
def gb(d,i):
    if not 0 <= i <= d: return R.zero
    if i == 0 or i == d: return R.one
    return gb(d-1,i-1) + q**i*gb(d-1,i)

@cache
def flag(d,e,punct,m):
    if not m: return R.one
    r = m.bit_length()
    lo = m ^ (1 << (r-1))
    v = R.zero
    for i in range(max(0,r-e),min(d,r)+1):
        h = r-i
        t = gb(d-1,i-1) if punct else R.zero
        ways = (gb(d,i)-t)*flag(i,h,False,lo)
        if t and i != 1:
            ways += t*flag(i,h,True,lo)
        v += comb(e,h)*ways
    return v

def gamma(f):
    h = list(f)
    for bit in (1,2,4,8,16):
        for m in range(32):
            if bit & m: h[m] = h[m]-h[m^bit]
    return tuple(sum(h[31^s] for s in range(16)
                     if not s&(s<<1) and s.bit_count()==i) for i in range(3))

row = [gamma([flag(6,j,True,m) for m in range(32)]) for j in range(6)]
u, theta = symbols("u theta")
v = [0]*3
for h in range(6):
    for i,f in enumerate(row[0]):
        assert all(m[0]+3*h <= 18 for m in f)
        v[i] += Rational(6,factorial(h))*int(f.get((18-3*h,),0))*u**h
    row = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(row,row[1:])]
v = [factor(x + theta*u**3*y) for x,y in zip(v,(-1,-22,-28))]
print("lim 6*q^(-18) (a,b,c):",v)
for e in [0,1]:
    a,b,c = [x.subs({u:1,theta:e}) for x in v]
    print("j=q^3, endpoint",e,"limit scaled vector", (a,b,c),
          "normalized ratio", b*b/(4*a*c))

# Explicit binary geometry, with no Gaussian counts or flag-h transform.
def indices(m):
    while m:
        bit = m & -m
        yield bit.bit_length()-1
        m ^= bit

levels = [{1}]
for d in range(5):
    nxt = set()
    for U in levels[-1]:
        pts = tuple(indices(U))
        for x in range(1,64):
            if not (U >> x) & 1:
                nxt.add(U | sum(1 << (x ^ y) for y in pts))
    levels.append(nxt)
p = 8
cores = [[U & ~(1 << p) for U in lev if U != (1 | (1 << p))]
         for lev in levels]
def prod(a,b):
    v = 0
    while b:
        if b & 1: v ^= a
        a <<= 1
        if a & 8: a ^= 0b1011
        b >>= 1
    return v

blocks = set()
for a in range(8):
    for b in range(8):
        U = 0
        for z in range(8):
            z2 = prod(z,z)
            w = prod(a,z) ^ prod(b,z2) ^ prod(0^1^2,prod(z2,z2))
            U |= 1 << (z | (w << 3))
        blocks.add((U,7))
assert len(blocks) == 64
assert all((U & V).bit_count() <= 2 for U,_ in blocks for V,_ in blocks if U!=V)

rank = {(U,S):d+S.bit_count() for d,lev in enumerate(cores)
        for U in lev for S in range(8) if d+S.bit_count() <= 5}
removed = [y for y,r in rank.items() if r==5
           and any(y[0] & U == y[0] for U,_ in blocks)]
assert len(removed) == 640
for y in removed: del rank[y]
rank.update(dict.fromkeys(blocks,5))
objects = sorted(rank,key=rank.get)
idx = {x:i for i,x in enumerate(objects)}
rk = [rank[x] for x in objects] + [6]
allcores = [U for lev in cores for U in lev]
@cache
def subcores(U):
    return [V for V in allcores if U & V == V]
down = []
for i,(U,S) in enumerate(objects):
    down.append(sorted(y for V in subcores(U) for T in range(8) if T & S == T
                       if (y := idx.get((V,T),-1)) >= 0 and y != i))
down.append(list(range(len(objects))))
assert all(not ys or ys[-1]<i for i,ys in enumerate(down))

# Theorem 4.1 grouped by penultimate flat. Rank-five lower-interval
# polynomials are unused because a final jump of one has zero weight.
H = {0:(1,)}
for x in range(1,len(down)):
    r = rk[x]
    if r == 5: continue
    mu = dict.fromkeys(down[x],-1)
    for y in reversed(down[x]):
        for z in down[y]:
            mu[z] -= mu[y]
    out = [(-1)**r*mu[0]] + [0]*(r-1)
    for y in down[x]:
        gap = r-rk[y]
        if gap == 1: continue
        w = (-1)**gap*mu[y]
        for h,coef in enumerate(H[y]):
            for shift in range(1,gap):
                out[h+shift] += w*coef
    H[x] = tuple(out)
full = H[len(objects)]
assert full == (153714,2474027,8296708,8296708,2474027,153714)
print("literal flats by rank:",[rk.count(i) for i in range(7)])
print("rank-5 flats removed/added:",len(removed),len(blocks),"Theorem 4.1:",full)
```
