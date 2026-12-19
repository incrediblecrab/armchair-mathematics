```python
from math import comb
from bisect import bisect_left
from itertools import accumulate
from functools import cache
import sympy as sp

# Phi(h) = K(m,t-h) at integer h, linearly interpolated in between.
# At each integer endpoint the boundary hole level is either complete
# or consists of all sets containing private coordinate 1.
@cache
def K(m,t):
    if t <= 0:
        return 1 << m
    if t > m:
        return 0
    z = m-(m-t)%2
    return (1 << (m-z))*sum(comb(z,i) for i in range((z-t)//2+1))

@cache
def shadow(m,r,x,d):
    if not x or not d:
        return x
    if x == comb(m,r):
        return comb(m,r+d)
    cut = comb(m-1,r-1)
    if x <= cut:
        return shadow(m-1,r-1,x,d)
    return comb(m-1,r+d-1)+shadow(m-1,r,x-cut,d)

def chord_test(k,m):
    t = 2*k
    L = list(accumulate(comb(m,i) for i in range(m+1)))
    def cap(x,c):
        d = t-c-1
        r = bisect_left(L,x)
        if r+d > m:
            return 0
        return (1<<m)-(L[r+d-1] if r+d else 0)-shadow(
            m,r,x-(L[r-1] if r else 0),d)
    phi = lambda h: K(m,t-h)
    tested = strict = 0
    for i in (0,1):
        a,b = phi(i),phi(i+1)
        for c in (0,1):
            u,v = phi(2*c-i),phi(2*c-i-1)
            assert cap(a,c)==u and cap(b,c)==v
            for x in range(a,b+1):
                gap = (b-x)*u+(x-a)*v-(b-a)*cap(x,c)
                assert gap >= 0
                tested += 1
                strict += gap>0
    return tested,strict

for k in range(2,6):
    print("k",k,"(chord checks, strict) by private side",
          [chord_test(k,m) for m in (4*k-1,4*k)],flush=True)
    shadow.cache_clear()

# The chord bound holds for every k>=2: on each half-level, the as-yet
# unfilled part of the upper shadow has density at least that of the
# partial level, by counting inclusions on the m-1 remaining coordinates.
# Thus cap(Phi(h),c) <= Phi(2c-h), with equality at integer h.
#
# Sort section sizes as (empty, smaller singleton, larger singleton, full).
# A table with full < Phi(0) is dominated by the constant Phi(0).
# Otherwise the larger singleton can be raised to Phi(0) if necessary:
# cap(Phi(2),1)=Phi(0), and both smaller sections are self-compatible.
# Write the larger singleton as Phi(l) and the full trace as Phi(f).
# Self-tests and nesting give 0<=l<=1, l<=f<=2; the c=1 chord gives
# l+f<=2. The c=0 chords bound the two smaller sections by Phi(-f)
# and Phi(-l). This dominating vector is affine on each side of f=1.
def vertices(low):
    # Halfplanes A*l+B*f <= C. Compute vertices using only integer arithmetic.
    hp=[(-1,0,0),(1,0,1),(1,-1,0),(0,1,2),(1,1,2),
        (0,1,1) if low else (0,-1,-1)]
    vs=set()
    for a,b,c in hp:
        for d,e,g in hp:
            det=a*e-b*d
            if not det:
                continue
            x,y=c*e-b*g,a*g-c*d
            if det<0:
                x,y,det=-x,-y,-det
            if all(A*x+B*y<=C*det for A,B,C in hp):
                assert x%det==y%det==0
                vs.add((x//det,y//det))
    return sorted(vs)
print("triangles (larger singleton,full) heights",vertices(True),vertices(False))
vs=sorted(set(vertices(True)+vertices(False)))
assert vs==[(0,0),(0,1),(0,2),(1,1)]

def profiles(vals):
    return {(l,f):tuple(vals[2+h] for h in (-f,-l,l,f)) for l,f in vs}

def prefixes(z):
    return list(accumulate(z[i] for i in (0,2,1,3)))

def advantage(z,y):
    return [sp.factor(i-j) for i,j in zip(prefixes(z),prefixes(y))]

flat,middle,two,one=vs
P,W,V,D,G,E,C=sp.symbols("P W V D G E C")
A=profiles([P-W,P,P+W,P+W+V,P+W+2*V])
B=profiles([D-C,D-G,D,D+G,D+E])
print("A one vs middle,two prefix advantages",
      advantage(A[one],A[middle]),advantage(A[one],A[two]))
print("B flat vs middle,one prefix advantages",
      advantage(B[flat],B[middle]),advantage(B[flat],B[one]))

# Normalize by C=binom(4k,k), and write R=D/C for the binomial tail ratio.
# 1<=R<3/2 because each successive backward binomial ratio is <1/3.
k,R=sp.symbols("k R",positive=True)
rat=sp.Rational
subs={P:R/2-rat(3,8), W:3*k/(4*(4*k-1)),
      V:rat(3,4)-3*k/(4*(4*k-1)), D:R,G:rat(3,4),
      E:3*k/(k+1), C:1}
print("V-W normalized:",sp.factor((V-W).subs(subs)))
def gap(i,j):
    return sp.factor(2*R**2-sum(x*B[j][h] for x,h in
                         zip(A[i],(3,1,2,0))).subs(subs))
for i in (flat,one):
    for j in (flat,two):
        print("normalized gap A",i,"B",j,":",gap(i,j))
assert gap(one,flat)==0
assert sp.factor(gap(one,two)-
        (rat(3,4)-(2*k-1)/(k+1)*(R/2-rat(3,8))))==0
assert sp.factor(gap(flat,two)*8*(4*k-1)*(k+1)/(2*k-1)
                 -(16*R-3+k*(6-4*R)))==0
print("one/two gap at worst R=3/2:",sp.factor(gap(one,two).subs(R,rat(3,2))))
print("flat/two scaled gap = (16R-3)+k(6-4R); flat/flat gap positive.")
```
