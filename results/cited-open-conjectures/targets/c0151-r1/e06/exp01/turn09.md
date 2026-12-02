```python
from fractions import Fraction as F
from functools import reduce
from itertools import combinations
from math import gcd, lcm, comb
import sympy as S

# Replace the lower-degree limiting-graph obstruction by finite graphs,
# and obtain a short hand-checkable interval certificate for the survivor.
y = S.symbols("y")
H = [(1+y)**2/9] + [(1+y)**2*(y-2)*y**j for j in range(3)]
f = [S.expand(y*y*g) for g in H]
rows = {}
def add(name, v):
    rows[name] = tuple(F(z) for z in v)
def spectrum(name, spec):
    add(name, [4*int(i==0)-sum(m*g.subs(y,z) for z,m in spec) for i,g in enumerate(f)])

add("H(0)-1", [g.subs(y,0)-int(i==0) for i,g in enumerate(H)])
add("-H'(2)", [-S.diff(g,y).subs(y,2) for g in H])
spectrum("K2", [(F(-3,2),1),(F(3,2),1)])
for r in range(2,13):
    spectrum(("K3 x K_r",r), [(F(2*(r-1),r),1),(-F(r-1,r),2),
                              (-F(2,r),r-1),(F(1,r),2*(r-1))])
for z in [F(3,2),F(7,4),F(15,8),F(1),F(1,4),F(1,2),F(-3,2)]:
    add(("H point",z),[g.subs(y,z)-int(i==0 and z>=0) for i,g in enumerate(H)])

def primitive(v):
    den=lcm(*(q.denominator for q in v))
    w=[int(den*q) for q in v]
    d=reduce(gcd,w)
    return tuple(i//abs(d) for i in w)

# Signed maximal minors give nonnegative multipliers without LP tolerances.
def dual(keys,k):
    rs=[primitive(rows[key][:k+1]) for key in keys]
    M=S.Matrix([r[1:] for r in rs]).T
    v=[(-1)**i*M[:,[j for j in range(k+1) if j!=i]].det() for i in range(k+1)]
    if not (all(x>0 for x in v) or all(x<0 for x in v)): return
    v=[abs(x)//abs(reduce(gcd,v)) for x in v]
    c=sum(a*r[0] for a,r in zip(v,rs))
    if c>=0: return
    assert [sum(a*r[i] for a,r in zip(v,rs)) for i in range(k+1)]==[c]+[0]*k
    return (len(str(rs))+len(str(v)),keys,rs,v,c)

for k in (2,3):
    prefix=("H(0)-1","-H'(2)","K2")
    tries=[prefix] if k==2 else [prefix+(name,) for name in rows if name not in prefix]
    good=[z for keys in tries if (z:=dual(keys,k)) is not None]
    if not good:
        good=[z for keys in combinations(rows,k+1) if (z:=dual(keys,k)) is not None]
    if good:
        _,keys,rs,v,c=min(good,key=lambda z:z[0])
        print("degree",k+4,"row order",keys,"primitive rows",rs,
              "positive integer multipliers",v,"sum",(c,)+(0,)*k,flush=True)
    else:
        print("no finite obstruction in this short list for degree",k+4,flush=True)

H8=S.expand(-(1+y)**2*(2*y**4-7*y**3-4*y**2+40*y-45)/45)
gminus=S.cancel(45*H8/(1+y)**2)
gplus=S.cancel(45*(H8-1)/(y*(2-y)))
def bern(g,a,b):
    t=S.symbols("t")
    p=S.Poly(g.subs(y,a+(b-a)*t),t)
    return tuple(sum(p.nth(j)*S.Rational(comb(i,j),comb(p.degree(),j)) for j in range(i+1))
                 for i in range(p.degree()+1))
def split(g,a,b):
    z=bern(g,a,b)
    if min(z)>=0: return [(a,b,z)]
    mid=(a+b)/2
    return split(g,a,mid)+split(g,mid,b)
for g,a,b in [(gminus,-S.Rational(3,2),S.Integer(0)),(gplus,S.Integer(0),S.Integer(2))]:
    print("quartic",g,"nonnegative Bernstein coefficients on subintervals",split(g,a,b))
```
