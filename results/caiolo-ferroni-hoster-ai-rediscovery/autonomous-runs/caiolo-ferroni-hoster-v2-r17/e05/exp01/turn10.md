```python
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

x = sp.Symbol("q")
q = sp.Poly(x, x, domain=sp.ZZ)
one, zero = q**0, 0*q

@cache
def gb(n,k):
    if k==0 or k==n: return one
    return gb(n-1,k-1)+q**k*gb(n-1,k)

@cache
def H(n):
    if n==0: return (one,)
    h=[q**comb(n,2)]+[zero]*(n-1)
    for k in range(n-1):
        a=gb(n,k)*q**comb(n-k,2)
        for i,b in enumerate(H(k)):
            for j in range(1,n-k): h[i+j]+=a*b
    return tuple(h)

def G(n):
    g=[]
    for i in range((n-1)//2+1):
        g.append(H(n)[i]-sum((a*comb(n-1-2*j,i-j) for j,a in enumerate(g)),zero))
    return (g+[zero]*3)[:3]

P,X,Y,Z=map(G,(6,5,4,3))
N=q*(q+1); D=(q-1)**3
def vertex(m,e,b,c,d):
    return tuple(p-(q+1+D*m)*a+(1+D*e)*y-(1+D*b)*ty+D*c*z+D*d*tz
                 for p,a,y,ty,z,tz in zip(P,X,Y,[zero]+Y[:2],Z,[zero]+Z[:2]))

F=vertex(0,0,0,0,0)
E=vertex(q*q,N,N,-1,2)
single=vertex(q*q-1,q*q-1,N,0,1)
def col(p): return vertex(q*q-p,q-1+q*(q-p),N-1,0,1-p)
V0=vertex(q*q,N,N,0,0)
V1=vertex(q*(q-1),0,N,0,0)
V2=vertex(q*(q-2),0,0,0,0)
a,b,c=F; A,B,C=E
u=b*C-B*c
v=a*B-A*b
w=a*C-A*c
def slack(h): return w*h[1]-u*h[0]-v*h[2]
assert slack(E)==slack(F)==zero
def balance(h): return u*h[0]-v*h[2]

# A nonempty pattern with m holes has e<=m empty affine lines:
# each hole lies on at most q empty lines, since its line to a fixed
# retained point is not empty. Double-count hole/empty-line incidences.
# Thus n_0 <= sum_{j>=1}(q-j)n_j. After interpolating j>=2 between
# j=2 and j=q, the only new extreme rays pair one partly occupied line
# with q-1 or q-2 empty lines. Denominators are omitted (positive).
ss={"u":u,"v":v,"w":w,"full balance":balance(F),"negative empty balance":-balance(E),
    "occupancy1":slack(V1),"occupancy2":slack(V2),
    "empty+occupancy1":(q-1)*slack(V0)+slack(V1),
    "empty+occupancy2":(q-2)*slack(V0)+slack(V2),
    "singleton":slack(single),"col2":slack(col(2)),"colq":slack(col(q)),
    "4uv-5w²":4*u*v-5*w**2}
for name,p in ss.items():
    if p==zero:
        print(name,"identically zero")
        continue
    div=0
    while p.TC()==0:
        p=p.exquo(q); div+=1
    order=0
    while p.eval(1)==0:
        p=p.exquo(q-1); order+=1
    pos=None
    for k in range(2,31):
        coeff=p.shift(k).all_coeffs()
        if min(coeff)>=0 and coeff[-1]>0:
            pos=(k,min(coeff),coeff[-1]); break
    print(name,"stripped q and q-1 powers",div,order,"degree",p.degree(),
          "(positive from, minimum coefficient, constant)",pos,
          "value at 5",p.eval(5),flush=True)

for k in (2,3,4,5,7,29,97):
    def at(h): return tuple(int(p.eval(k)) for p in h)
    aa,bb,cc=at(F); AA,BB,CC=at(E)
    s,t=int(balance(F).eval(k)),int(balance(E).eval(k))
    p=min(Fraction(1),max(Fraction(0),Fraction(s,s-t)))
    a0,b0,c0=[l*(1-p)+h*p for l,h in zip((aa,bb,cc),(AA,BB,CC))]
    print("full/empty continuous optimum",k,"fraction empty",p,"R",4*a0*c0/b0**2)

# A genuinely collinear/spanning mixture (no empty or singleton planes)
# suffices to attain the same limiting ratio.
for name,h in (("full + collinear pair",tuple(a+b for a,b in zip(F,col(2)))),
               ("full + entire affine line",tuple(a+b for a,b in zip(F,col(q))))):
    a,b,c=h; num=4*a*c; den=b*b
    assert num.degree()==den.degree()
    print(name,"twice half-mixture leading terms",[(p.degree(),p.LC()) for p in h],
          "exact limiting R",Fraction(int(num.LC()),int(den.LC())))
```
