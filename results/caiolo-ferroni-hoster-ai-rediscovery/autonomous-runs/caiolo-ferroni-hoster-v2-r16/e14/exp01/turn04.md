```python
from functools import cache
from math import comb
from collections import defaultdict
from fractions import Fraction
import sympy as sp
from sympy.polys.rings import ring

# The only uncovered rank-five region: d=4, m-d=1. Work without a
# common denominator so factors introduced by clearing it cannot mask signs.
R,p,q = ring("p,q", sp.ZZ)
zero,one = R.zero,R.one

@cache
def gb(which,n,k):
    if not 0 <= k <= n: return zero
    if not k: return one
    v = p if which == 0 else q
    return gb(which,n-1,k-1) + v**k*gb(which,n-1,k)

@cache
def multiplicity(s,h,l,j,b,k):
    return (gb(0,h,b)*gb(0,l,k)*p**((h-b)*k) *
            sum((-1)**i*p**comb(i,2)*gb(0,h-b,i)*gb(1,s-b-i,j-b-i)
                for i in range(min(h-b,j-b)+1)))

def proper(s,h,l):
    for j in range(s+1):
        for k in range(l+1):
            if j+k == s+l: continue
            for b in range(min(j,h)+1):
                yield (j,b,k),multiplicity(s,h,l,j,b,k)

def D(g,x):
    return (-1)**g*sum(x**i for i in range(g+1))

@cache
def F(s,h,l,x):
    if not s+l: return one
    return -sum(n*D(s+l-j-k,x)*F(j,b,k,x)
                for (j,b,k),n in proper(s,h,l))

def H(x):
    return sum(n*((-x)**(5-j-k)-D(5-j-k,x))*F(j,b,k,x)
               for (j,b,k),n in proper(4,4,1))

A,C = H(0),H(-1)
B4 = H(1)-16*A-C
assert all(v%4 == 0 for v in B4.values())
B = R.from_dict({k:v//4 for k,v in B4.items()})
assert A == p**4*q**6  # independently: the dense hyperplane is modular

# Independent symbolic flag-h calculation on the same flat types.
@cache
def alpha(s,h,l,mask):
    if mask==0: return one
    r=mask.bit_length()
    return sum(n*alpha(j,b,k,mask^(1<<(r-1)))
               for (j,b,k),n in proper(s,h,l) if j+k==r)

def beta(mask):
    return sum((-1)**((mask^s).bit_count())*alpha(4,4,1,s)
               for s in range(16) if s&mask==s)

assert (A,B,C)==(beta(15),beta(14)+beta(13)+beta(11),beta(10))
for name,f in zip("ABC",(A,B,C)):
    print(name,"=",sp.factor(f.as_expr()))

def wedge(f,E,bounded=False):
    # Tail: q=p^E(1+v). Bounded: q=p^E(1+p*v)/(1+v),
    # multiplied by (1+v)^deg_q(f). Finally put p=2+s.
    deg=max(j for i,j in f)
    c=defaultdict(int)
    for (i,j),a in f.items():
        for h in range(j+1):
            z=int(a)*comb(j,h)
            if bounded:
                for l in range(deg-j+1):
                    c[i+E*j+h,h+l]+=z*comb(deg-j,l)
            else:
                c[i+E*j,h]+=z
    shifted=defaultdict(int)
    for (i,j),a in c.items():
        if a:
            for k in range(i+1):
                shifted[k,j]+=a*comb(i,k)*2**(i-k)
    return shifted

def at(f,P,Q):
    return sum(int(a)*P**i*Q**j for (i,j),a in f.items())

for c in (4,8,9):
    f=B*B-c*A*C
    print("B^2-%dAC: q-degree, leading q coefficient:"%c,
          max(j for i,j in f),
          sp.factor(sum(int(a)*p.as_expr()**i for (i,j),a in f.items()
                        if j==max(v for u,v in f))))
    for E in range(2,13):
        tail=wedge(f,E)
        point=[v for (i,j),v in tail.items() if not j]
        good=min(tail.values())>=0
        print("  E",E,"negative coefficients: at q=p^E",sum(v<0 for v in point),
              "on q>=p^E",sum(v<0 for v in tail.values()),
              "on [p^E,p^(E+1)]",
              0 if good else sum(v<0 for v in wedge(f,E,True).values()),
              "base constant",tail[0,0])
        if min(point)<0:
            S=sp.Symbol("s")
            poly=sp.Poly.from_dict({(i,):v for (i,j),v in tail.items() if not j},
                                   S,domain=sp.ZZ)
            roots=poly.intervals(inf=0)
            print("    nonnegative s=p-2 roots",roots)
            stop=int(roots[-1][0][1])+5 if roots else 5
            for P in sp.primerange(2,stop+1):
                Q=int(P)**E
                if at(f,P,Q)<0:
                    vals=tuple(at(g,P,Q) for g in (A,B,C))
                    print("    actual field with B^2-%dAC<0"%c,
                          "(p,m,d,e,R)",(P,5,4,E,5),"gamma",vals,
                          "Delta",vals[1]**2-4*vals[0]*vals[2],flush=True)
                    break
        if good: break

for P,Q in ((2,4),(2,8),(3,9),(5,25)):
    a,b,c=(at(g,P,Q) for g in (A,B,C))
    print("(p,q,m,d)",(P,Q,5,4),"gamma",(a,b,c),
          "Delta",b*b-4*a*c,"ratio",Fraction(b*b,4*a*c))
```
