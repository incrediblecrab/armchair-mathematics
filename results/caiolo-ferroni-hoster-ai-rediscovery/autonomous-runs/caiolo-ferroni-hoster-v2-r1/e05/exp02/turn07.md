```python
import sympy as s
from functools import reduce
from itertools import combinations
from operator import or_
from random import Random

q,n,z = s.symbols("q n z")
T=q*q+q+1
H=q*T+1
V=q*H+1
planes=(q*q+1)*V
through=(q*q+1)*T
g1=q*(q*q+1)
g2=q*q*(q+1)
M=q*(q+1)*(q*q+1-z)/T
c=(q**3-q-2)/((T-2)*T)
U=M-c*(z-2)*(z-q-1)
def cert(label,expr):
    a,b=s.fraction(s.factor(expr))
    a,b=(s.Poly(w,q).shift(2) for w in (a,b))
    assert min(a.all_coeffs())>=0 and min(b.all_coeffs())>=0 and b.TC()>0
    print(label, "at q=2:", a.TC()/b.TC(), "shifted coefficient minima:",
          min(a.all_coeffs()),min(b.all_coeffs()))

# Close the q=2 case by bounding M(z) at q+1, not at T,
# when a spanning trace has at most q+1 points.
cert("curvature",c)
cert("empty trace",U.subs(z,0))
cert("singleton trace",U.subs(z,1)-q*(q+1)+(q+1)*g1/T)
cert("small spanning trace",M.subs(z,q+1)-2*q*q+3*q*g1/T)
coef=(g2-g1)/(T*q*(q+1))
slack=U-2*q*q+g1/T*z*(q+1)**2/(z+q)+coef*z*(z-1)
cert("large trace concavity",c-coef)
cert("large trace left endpoint",slack.subs(z,q+1))
assert s.factor(slack.subs(z,T))==0

# For n>=H, the number of empty hyperplanes is <=V^2/(nH)
# <=(q+1/H)^2 < q^2+1; use integrality. At least n hyperplanes
# are spanned in a rank-5 restriction: their complement vectors
# span those of all flats, by downward induction using the covers.
# Complement vectors of the n singletons are independent.
cert("integer rounding",q*q+1-(V/H)**2)
S1=n*through
S2=n*(n-1)*T
E2=S2-(q+2)*S1+2*(q+1)*planes
slope=q*q*(q**3-q*q-q-1)
base=-q*(q+1)+n*slope-planes*M.subs(z,0)-s.diff(M,z)*S1+c*E2
Dlo=base+2*q*(V-q*q)+q*(q-1)*n
for i in range(3):
    term=s.factor((s.diff(Dlo,n,i)/s.factorial(i)).subs(n,H))
    print("coefficient of (n-H)^%d:"%i,term)
    cert("density bound",term)
assert s.factor(Dlo.subs(n,H)-q*q*(q**3-2*q-1))==0

# Independent binary flag enumeration on actual point sets, including
# size H with points exchanged out of a hyperplane. A flat is identified
# by the unique ambient space spanned by its retained points.
def members(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask ^= b
def extend(space,v):
    return space | (1<<v) | reduce(or_,(1<<(u^v) for u in members(space)),0)
levels=[{0}]
for i in range(5):
    levels.append({extend(a,v) for a in levels[-1] for v in range(1,32) if not a&(1<<v)})
assert list(map(len,levels))==[1,31,155,155,31,1]
low={a:[b for b in levels[i-1] if b&a==b] for i in range(1,6) for a in levels[i]}
def actual(X):
    kept=[[0]]+[[a for a in level if all(X&a&~b for b in low[a])] for level in levels[1:]]
    assert len(kept[5])==1
    flags=[1]; tails={0:{0:1}}
    for mask in range(1,16):
        j=mask.bit_length()
        prev=tails[mask^(1<<(j-1))]
        tails[mask]={a:sum(k for b,k in prev.items() if b&a==b) for a in kept[j]}
        flags.append(sum(tails[mask].values()))
    def beta(t):
        return sum((-1)**((t^i).bit_count())*flags[i] for i in range(16) if i&t==i)
    A,B,C=beta(15),beta(11)+beta(13)+beta(14),beta(10)
    return A,B,C,B-2*A-C
rng=Random(73)
for name,points in [
    ("hyperplane with one exchange",list(range(1,15))+[16]),
    ("four exchanges",list(range(1,12))+[16,17,18,19]),
    ("random n=15",rng.sample(range(1,32),15)),
    ("affine geometry",list(range(16,32))),
    ("random n=23",rng.sample(range(1,32),23)),
    ("full projective",list(range(1,32)))]:
    A,B,C,D=actual(sum(1<<v for v in points))
    lb=Dlo.subs({q:2,n:len(points)})
    assert D>=lb>0
    print(name,"gamma",(A,B,C),"actual gap",D,"certified lower bound",lb)
```
