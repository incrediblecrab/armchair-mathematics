```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import primerange

def canon(t):
    g = gcd(*(j-t[0] for j in t))
    v = tuple((j-t[0])//g for j in t)
    return min(v, tuple(v[-1]-j for j in reversed(v)))

S = (0,1,2,11,18,23,28,31,38,45,54,55,56)
short = Counter(p for t in combinations(S,5) if (p:=canon(t))[-1]<=18)
known = {(0,1,2,11,18):(49,120), (0,3,7,12,18):(25,8)}
assert set(short)==set(known)
patterns = sorted({canon((0,*c)) for c in combinations(range(1,19),4)})

# A complete list for a shorter class may transfer by a non-affine
# reparametrization. Test all projectivities of the five branch points,
# not just translations, dilations, and reflections.
def cr(t):
    a,b,c,x = t
    return F((x-a)*(b-c),(x-c)*(b-a))

def signature(t):
    # The five quartet j-invariants are a necessary prefilter only.
    out = []
    for v in combinations(t,4):
        z = cr(v)
        out.append(256*(1-z+z*z)**3/(z*z*(1-z)**2))
    return tuple(sorted(out))

buckets = defaultdict(list)
for t in patterns:
    buckets[signature(t)].append(t)

def ratsq(z):
    return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator

def projectivities(p,t):
    v = (cr(p[:3]+(p[3],)), cr(p[:3]+(p[4],)))
    K = F(p[1]-p[2],p[1]-p[0])
    for u in permutations(t):
        if (cr(u[:3]+(u[3],)),cr(u[:3]+(u[4],)))!=v:
            continue
        L = F(u[1]-u[2],u[1]-u[0])
        den = [K*(x-p[0])-L*(x-p[2]) for x in p]
        num = [u[2]*K*(x-p[0])-u[0]*L*(x-p[2]) for x in p]
        assert all(n==y*d and d for n,d,y in zip(num,den,u))
        # Division by these five factors must preserve square ratios
        # to carry square-progression lists over Q without a twist.
        yield u, all(ratsq(d/den[0]) for d in den)

# An order >8 after good reduction certifies infinite order over Q:
# a rational elliptic curve with full rational 2-torsion has torsion
# exponent at most 8 (Mazur). Use each class's actual known point too.
def add(P,T,B,C,l):
    if P is None: return T
    if T is None: return P
    x,y=P; u,v=T
    if x==u and (y+v)%l==0: return None
    if x==u:
        m=(3*x*x+2*(B+C)*x+B*C)*pow(2*y,-1,l)%l
    else:
        m=(v-y)*pow(u-x,-1,l)%l
    w=(m*m-B-C-x-u)%l
    return w,(m*(x-w)-y)%l

def rank_cert(t,a,q):
    b,c,d = [j-t[0] for j in t[1:]]
    B,C = b*(d-c),c*(d-b)
    for label,A,Q in [("constant",1,0),("listed",a+t[0]*q,q)]:
        roots = [isqrt(A+j*Q) for j in (0,b,c,d)]
        assert all(r*r==A+j*Q for r,j in zip(roots,(0,b,c,d)))
        X = F(b*c*(A+d*Q),A)
        Y = F(b*c*d*roots[1]*roots[2]*roots[3],roots[0]**3)
        assert Y*Y==X*(X+B)*(X+C)
        for l in primerange(3,150):
            if (B*C*(C-B)*X.denominator*Y.denominator)%l==0: continue
            P=tuple(z.numerator*pow(z.denominator,-1,l)%l for z in (X,Y))
            T=P
            for n in range(1,2*l+3):
                if T is None: break
                T=add(T,P,B,C,l)
            assert T is None
            if n>8: return label,l,n
    return None

print("Canonical classes examined:",len(patterns))
for p,(a,q) in known.items():
    geom,untwisted = [],[]
    for t in buckets[signature(p)]:
        maps = list(projectivities(p,t))
        if maps: geom.append(t)
        if any(ok for u,ok in maps): untwisted.append(t)
    print("Bottleneck class:",p,"multiplicity in support:",short[p])
    print("All branch-projective mates of span <=18:",geom)
    print("Mates carrying lists without a quadratic twist:",untwisted)
    certs = [(t,rank_cert(t,a,q)) for t in combinations(p,4)]
    print("Quartet, point used, good prime, reduction order:",certs)
    print("Certified lower bound on genus-five Jacobian rank:",
          sum(c is not None for t,c in certs))
```
