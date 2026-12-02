```python
from functools import cache
from fractions import Fraction as Q
from math import comb, lcm, isqrt
from collections import Counter
import sympy as sp

# Repeat the profile exclusion directly in the gamma basis, independently
# of the earlier base-X encoding of ordinary Chow coefficients.
t = sp.Symbol("t")
W = 1 << 192
geom = [1, 1]
for u in range(2, 31):
    geom.append(geom[-1] - W*geom[-2])
# geom[u] encodes (1+x+...+x^u)/(1+x)^u at t=W.
D = [(-1)**u*v for u,v in enumerate(geom)]
boolean = [1]
for u in range(1,31):
    boolean.append(-sum(comb(u,i)*boolean[i]*D[u-i] for i in range(u)))

@cache
def row(st,j,s):
    if not st:
        return boolean[s] if j==0 else 0
    m,r = st[-1]
    prev = st[:-1]
    m0,r0 = prev[-1] if prev else (0,0)
    if j<r:
        return sum(comb(m-m0,h)*row(prev,j-h,s+h)
                   for h in range(max(0,j-r0),min(m-m0,j)+1))
    assert j==r
    if r+s==0:
        return 1
    return -sum(comb(s,h)*row(st,i,h)*D[r+s-i-h]
                for i in range(r+1) for h in range(s+1) if (i,h)!=(r,s))

@cache
def nested(n,l,p):
    st = ()
    if p: st += ((n-p,n-p-1),)
    if l: st += ((n-l,n-l-2),)
    m,r0 = st[-1] if st else (0,0)
    r = n-4
    # In H=FV, eliminate F(bottom,top) using FD=delta:
    # V_u-D_u=(-1)^(u-1)(1+...+x^(u-1)) in ordinary coordinates.
    v = sum(D[r-j-1]*sum(comb(n-m,h)*row(st,j-h,h)
                          for h in range(max(0,j-r0),min(n-m,j)+1))
            for j in range(r))
    g = []
    for _ in range((r-1)//2+1):
        v,b = divmod(v,W)
        g.append(b)
    assert v==0
    return tuple(g)

def rounded_geomean(square):
    # Round sqrt(square) to the nearest multiple of 2^(floor(log2(sqrt))-5).
    z = (square.numerator.bit_length()-square.denominator.bit_length())//2
    unit = Q(2)**z
    while unit**2>square: unit /= 2
    while (2*unit)**2<=square: unit *= 2
    step = unit/32
    u = square/step**2
    h = isqrt(u.numerator//u.denominator)
    cmp = 4*u-(2*h+1)**2
    return step*(h+int(cmp>0 or (cmp==0 and h%2==1)))

@cache
def cuts(n):
    if n==14:
        return (Q(0),Q(-7,1024),Q(-11,128),Q(-1,2),None)
    g = nested(n,0,0)
    f = sp.Poly.from_list(list(reversed(g)),t)
    ints = f.intervals(eps=sp.Rational(1,2**90))
    assert len(ints)==len(g)-1 and all(k==1 and b<0 for ((a,b),k) in ints)
    roots = [(Q(-b),Q(-a)) for ((a,b),k) in reversed(ints)]
    out = [Q(0)]
    for (a,b),(c,d) in zip(roots,roots[1:]):
        z = rounded_geomean(a*c)
        assert z==rounded_geomean(b*d) and b<z<c
        out.append(-z)
    return (*out,None)

@cache
def score(n,l,p,k):
    g = nested(n,l,p)
    z = cuts(n)[k]
    if z is None: return g[-1]
    return (-1)**k*sum(v*z.numerator**i*z.denominator**(len(g)-1-i)
                       for i,v in enumerate(g))

@cache
def internal(n,l,p,k):
    return 0 if l==2 else score(n,l,p,k)-score(n,0,p,k)

@cache
def mixed(n,i,j,f,k):
    if i>j: return mixed(n,j,i,f,k)
    if f and i==1: return 0
    p = i+j+f
    q = score(n,0,p,k)-score(n,0,0,k)
    return q+sum(score(n,l,p,k)-score(n,l,0,k)-q for l in (i+f,j+f) if l>=3)

S = 2*lcm(*range(1,31))

@cache
def charge(n,i,opp,f,k):
    return opp*min([0]+[mixed(n,i,j,f,k)*(S//j) for j in range(2-f,opp+1)])

@cache
def side(n,m,opp,c,k,u,v):
    if m==1: return 0
    return comb(m,2)*min(
        min(S*internal(n,i,c+m,k)+u*charge(n,i,opp,0,k)//2,
            S*internal(n,i+1,c+m,k)+v*charge(n,i,opp,1,k)//2)//comb(i,2)
        for i in range(2,m+1))

def bound(n,a,b,c,k):
    U = score(n,0,0,k)
    assert U>0
    base = score(n,0,c+a,k)+score(n,0,c+b,k)-U
    if c>=3:
        base += internal(n,c,c+a,k)+internal(n,c,c+b,k)-(score(n,c,0,k)-U)
    val,u,v = max((S*base+side(n,a,b,c,k,u,v)+side(n,b,a,c,k,2-u,2-v),u,v)
                  for u in range(3) for v in range(3))
    return Q(val,S*U),u,v

base14=(364,248442,7789389,35809896,23115743)
joined14=(299,196328,6093970,27860410,17913769)
def sturm(g):
    h = sp.Poly(sum(v*t**i*(1+t)**(9-2*i) for i,v in enumerate(g)),t)
    seq = h.sqf_part().sturm()
    def variations(s):
        s=[sp.sign(a) for a in s if a!=0]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return (h.sqf_part().degree(),
            tuple(variations(s) for s in
                  ([(-1)**p.degree()*p.LC() for p in seq],
                   [p.eval(0) for p in seq],[p.LC() for p in seq])))
print("actual 14-point examples: H square-free degree/Sturm",sturm(base14),sturm(joined14))

count=Counter()
worst=None
for n in range(14,31):
    per=None
    for c in range(2,n-1):
        for b in range(1,(n-c)//2+1):
            a=n-b-c
            count["profiles"]+=1
            for k,cut in enumerate(cuts(n)):
                z,u,v=bound(n,a,b,c,k)
                count["signs"]+=1
                item=(z,(n,c,a,b,k,str(cut),u,v))
                if per is None or item<per: per=item
    if worst is None or per<worst: worst=per
    print("n",n,"degree",len(cuts(n))-1,"minimum bound/uniform, rounded down in ppm",
          (10**6*per[0]).numerator//(10**6*per[0]).denominator,flush=True)
print("totals",dict(count),"exact worst ratio and (n,c,a,b,k,cut,u,v)",worst)
```
