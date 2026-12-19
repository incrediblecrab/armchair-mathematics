```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
import sympy as sp

# Target the shortest double-split five in the surviving SAT model.
I = (0, 2, 3, 8, 12)
base = (2, 3, 8)
P = (0, 8, 11, 12, 22, 25, 32, 41, 45, 48, 50, 51, 55)
t = sp.symbols("t")

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

def sqf(x):
    return sq(x.numerator) and sq(x.denominator)

@lru_cache(None)
def fac(n):
    return tuple((int(p), int(e)) for p,e in sp.factorint(abs(n)).items())

@lru_cache(None)
def sc(n):
    assert n
    s = 1 if n > 0 else -1
    for p,e in fac(n):
        if e % 2:
            s *= p
    return s

def signed_sf_divs(n):
    ds = [1]
    for p,_ in fac(n):
        ds += [p*d for d in ds]
    return tuple(d for u in ds for d in (u,-u))

i,j,k = base
v,w = j-i,k-i
D = v*t*t-w
K = 4*t*(t-1)*(w-v*t)
# Relative to the square at i, the slope is K/D². This parametrizes
# every nonconstant positive-term solution: t=(root_k-1)/(root_j-1).
zs = sorted(set(I)-set(base))
def get_factors(z):
    f = sp.Poly(D**2+(z-i)*K,t)
    c, fs = sp.factor_list(f)
    assert len(fs)==2 and all(g.degree()==2 and e==1 for g,e in fs)
    g,h = [g for g,_ in fs]
    res = int(sp.resultant(g.as_expr(),h.as_expr(),t))
    assert res
    return (int(c),tuple(map(int,g.all_coeffs())),tuple(map(int,h.all_coeffs())),
            res,signed_sf_divs(int(c)*res))

data = [get_factors(z) for z in zs]
print("seed, base, extra indices", I,base,zs)
for z,(c,f,g,r,ds) in zip(zs,data):
    print("extra", z,"content, primitive quadratic factors, resultant, twist support:",
          c,f,g,r,ds)

def val(f,u,v):
    a,b,c=f
    return (a*u+b*v)*u+c*v*v

# For primitive (u,v), primes outside c*Res(f,g) cannot occur to
# odd order in f(u,v) when c*f(u,v)*g(u,v) is square. If [f]=d
# in Q*/Q*², then [g]=[c*d]. A zero extra hit cannot be a win.
pairs = set(product(data[0][4],data[1][4]))
print("initial twist pairs",len(pairs))
for p in list(sp.primerange(2,114)):
    p=int(p)
    M=p
    while M*p<=400:
        M*=p
    residues={x*x%M for x in range(M)}
    charts = [(u,1) for u in range(M)]+[(1,vv) for vv in range(0,M,p)]
    sides=[]
    for h,(c,f,g,_,_) in enumerate(data):
        active={b[h] for b in pairs}
        side=[]
        for u,vv in charts:
            a,b=val(f,u,vv)%M,val(g,u,vv)%M
            side.append(tuple(d for d in active if d*a%M in residues
                              and sc(c*d)*b%M in residues))
        sides.append(side)
    good=set()
    for left,right in zip(*sides):
        good.update(product(left,right))
    old=len(pairs)
    pairs &= good
    if len(pairs)!=old:
        print("after modulus",M,"twist pairs",len(pairs))
print("locally surviving pairs",sorted(pairs))

@lru_cache(None)
def quartic_chart(p,M):
    return ({x*x%M for x in range(M)},
            tuple((x*x%M,pow(x,4,M)) for x in range(M)),
            tuple((x*x%M,pow(x,4,M)) for x in range(0,M,p)))

@lru_cache(None)
def alpha_bound(A,B):
    # Isogeny descent for Y²=X(X²+AX+B). Any global image class d
    # requires W²=d U⁴+A U²V²+(B/d)V⁴ with coprime U,V.
    places=[]
    for p,_ in fac(2*B*(A*A-4*B)):
        M=p
        while M<=1024:
            places.append((M,p))
            M*=p
    places.sort()
    out=[]
    for d in signed_sf_divs(B):
        c=B//d
        if sq(d) or sq(c):
            out.append(d)
            continue
        if d<0 and c<0 and (A<=0 or A*A<4*B):
            continue
        for M,p in places:
            R,all_t,nonunits=quartic_chart(p,M)
            if (not any((d*x4+A*x2+c)%M in R for x2,x4 in all_t)
                and not any((c*x4+A*x2+d)%M in R for x2,x4 in nonunits)):
                break
        else:
            out.append(d)
    return tuple(sorted(out))

def small_model(A,B):
    g=1
    for p,e in fac(B):
        for _ in range(e//4):
            if A%(g*g*p*p):
                break
            g*=p
    return A//g**2,B//g**4,g

def disc(f):
    a,b,c=f
    return b*b-4*a*c

def mixed(f,g,d):
    a,b,c=f
    h,j,k=g
    H=b*j-2*a*k-2*c*h
    d1,d2=disc(f),disc(g)
    A,B,G=small_model(-2*d*H,d*d*d1*d2)
    assert B and A*A!=4*B
    return A,B,G,d2

def rational_roots(a,b,c):
    if a==0:
        assert b or c
        return {F(-c,b)} if b else set()
    delta=b*b-4*a*c
    if not sq(delta):
        return set()
    return {F(-b+e*isqrt(delta),2*a) for e in (-1,1)}

def possible_ts(f,g,d,A,B,G,d2):
    # s=f/g; d*s and disc(f-s*g) are rational squares. Consequently
    # X=d*d2*s lies on Y²=X(X²-2*d*H*X+d²*d1*d2), by multiplying
    # those two squares by (d*d2)². On the scaled model x=X/G².
    #
    # At rank zero all points are torsion. Both x and B/x (translation
    # by (0,0)) have 9 times their value integral: pass to the integral
    # short model with abscissa 9*x+3*A and apply Nagell-Lutz.
    # Thus 9*x divides 81*B, with signs. No height cutoff.
    ts=set()
    for n in sp.divisors(abs(81*B)):
        for sign in (-1,1):
            x=F(sign*int(n),9)
            if not sqf(x*(x*x+A*x+B)):
                continue
            ratio=x*G**2/(d*d2)
            coef=[a*ratio.denominator-b*ratio.numerator for a,b in zip(f,g)]
            ts.update(rational_roots(*coef))
    return ts

def slope_at(t0):
    den=v*t0*t0-w
    if not den:
        return None
    h=4*t0*(t0-1)*(w-v*t0)/den**2
    if not h or any(1+(z-i)*h<=0 or not sqf(1+(z-i)*h) for z in I):
        return None
    return h/(1-i*h)

unresolved=[]
slopes=set()
for twist in sorted(pairs):
    done=False
    for left,right in product((0,1),repeat=2):
        c,f0,f1,_,_=data[0]
        C,g0,g1,_,_=data[1]
        f=(f0,f1)[left]; g=(g0,g1)[right]
        d=sc(twist[0]*twist[1]*(c if left else 1)*(C if right else 1))
        A,B,G,d2=mixed(f,g,d)
        L=alpha_bound(A,B)
        if len(L)>4:
            continue
        R=alpha_bound(-2*A,A*A-4*B)
        if len(L)*len(R)!=4:
            continue
        ts=possible_ts(f,g,d,A,B,G,d2)
        found={s for t0 in ts if (s:=slope_at(t0)) is not None}
        print("rank-zero cover: twists, factor choices, d, A,B,scale, image bounds, slopes",
              twist,(left,right),d,A,B,G,L,R,tuple(map(str,sorted(found))))
        slopes |= found
        done=True
        break
    if not done:
        unresolved.append(twist)

def canon(J):
    m=J[0]; h=gcd(*(z-m for z in J))
    U=tuple((z-m)//h for z in J)
    return min(U,tuple(U[-1]-z for z in U[::-1]))

print("unresolved twist pairs",unresolved)
print("complete positive nonconstant slope list?",not unresolved,"found",tuple(map(str,sorted(slopes))))
print("target placements in prior SAT model",[J for J in combinations(P,5) if canon(J)==canon(I)])
bench=[(n,isqrt(1+24*n)) for n in range(57) if sq(1+24*n)]
assert len(bench)==12
tests=0; best=None
for l0 in sorted(slopes):
    for h in range(1,56//I[-1]+1):
        for reverse in (0,1):
            l=(-l0/(1+I[-1]*l0) if reverse else l0)/h
            a,q=l.denominator**2,l.numerator*l.denominator
            for s in range(h*I[-1]-56,1):
                H=[(n,isqrt(a+(s+n)*q)) for n in range(57) if sq(a+(s+n)*q)]
                tests+=1
                best=max(best or 0,len(H))
                if len(H)>=13:
                    print("WIN: N,a,q,indices and roots,benchmark",57,a+s*q,q,H,bench)
                    raise SystemExit
print("exact slope-window tests, largest hit count",tests,best)
```
