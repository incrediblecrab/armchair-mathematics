```python
from itertools import product
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

v = sp.Symbol("q")
q = sp.Poly(v, v, domain=sp.ZZ)
one = q**0
zero = 0*q

@cache
def gauss(n,k):
    if k==0 or k==n: return one
    return gauss(n-1,k-1)+q**k*gauss(n-1,k)

@cache
def pg_h(n):
    if n==0: return (one,)
    out=[zero]*n
    red=[one]
    for k in range(1,n+1):
        for i,a in enumerate(red):
            for j,b in enumerate(pg_h(n-k)):
                out[i+j] += gauss(n,k)*a*b
        red=[(red[i-1]*q**k if i else zero) -
             (red[i] if i<len(red) else zero) for i in range(len(red)+1)]
    return tuple(out)

@cache
def G(n):
    h=pg_h(n); g=[]
    for i in range((n-1)//2+1):
        g.append(h[i]-sum((a*comb(n-1-2*j,i-j) for j,a in enumerate(g)),zero))
    return g

r=6
def pad(g): return tuple(list(g)+[zero]*(3-len(g)))
def times(g,k): return tuple(a*k for a in g)
def plus(*gs): return tuple(map(sum,zip(*gs)))
def shifted(g): return pad([zero]+G(g))
P,X,Y,Z=map(lambda n:pad(G(n)),(6,5,4,3))
tY,tZ=shifted(4),shifted(3)
D=(q-1)**3; N=q*(q+1)
base=plus(P,times(X,-(q+1)),Y,times(tY,-1))
cols=(times(X,-1),Y,times(tY,-1),Z,tZ)

def homogeneous(s):
    return plus(base,*(times(col,D*z) for col,z in zip(cols,s)))

def slack(h):
    a,b,c=h
    return 2*q*b-5*a-q**2*c

def shiftcoeff(p,k):
    return [int(a) for a in p.shift(k).all_coeffs()]

# A single linear inequality at all vertices of this outer box proves
# B^2>5AC, even though its vertices need not themselves be realizable.
boxes=list(product((0,q**2),(0,N),(0,N),(-1,0),(1-q,2)))
polys=[slack(homogeneous(s)) for s in boxes]
print("box vertices",len(boxes),"slack degrees",sorted({p.degree() for p in polys}))
threshold=None
for k in range(2,65):
    coeffs=[shiftcoeff(p,k) for p in polys]
    if all(min(c)>=0 and c[-1]>0 for c in coeffs):
        threshold=k
        print("all-box certificate q >=",k,"least coefficient",min(map(min,coeffs)),
              "least constant",min(c[-1] for c in coeffs))
        break
if threshold is None:
    print("box failed; nonpositive leading terms",sum(p.LC()<=0 for p in polys))
else:
    for k in range(2,threshold):
        print("box at q",k,"least slack",min(p.eval(k) for p in polys))

def finite_lines(k):
    def axb(a,x,b):
        if k!=4: return (a*x+b)%k
        z=(a if x&1 else 0)^((a<<1) if x&2 else 0)
        return (z^(7 if z&4 else 0))^b
    return ([sum(1<<(k*x+y) for y in range(k)) for x in range(k)] +
            [sum(1<<(k*x+axb(a,x,b)) for x in range(k))
             for a,b in product(range(k),repeat=2)])

for k in (2,3,4):
    ls=finite_lines(k)
    types={}
    for mask in range(1<<(k*k)):
        p=mask.bit_count()
        occ=[(mask&l).bit_count() for l in ls]
        e=occ.count(0)
        s=(k*k-p,e,e+occ.count(1),-int(p==0),
           2 if not p else 1 if p==1 else 1-p if max(occ)==p else 0)
        types.setdefault(s,mask)
    f0=int(slack(base).eval(k))
    cf=[int((D*slack(c)).eval(k)) for c in cols]
    minimum,s=min((f0+sum(a*b for a,b in zip(cf,t)),t) for t in types)
    print("all patterns",k,len(types),"min 2qB-5A-q^2 C",minimum,
          "signature",s,"affine mask",types[s])

empty=homogeneous((q**2,N,N,-1,2))
full=homogeneous((0,0,0,0,0))
for name,h in [('full',full),('empty',empty),('twice half mixture',plus(full,empty))]:
    a,b,c=h
    num=4*a*c; den=b*b
    lim=Fraction(int(num.LC()),int(den.LC())) if num.degree()==den.degree() else 0
    print(name,"(degree,leading coefficient)",[(p.degree(),p.LC()) for p in h],
          "lim 4AC/B^2",lim,"slack",sp.factor(slack(h).as_expr()))

# If the independent box loses too much, expose exactly which signature
# coordinates can hurt the proposed inequality and by how much.
for name,col in zip(("deleted","empty lines","empty+singleton lines",
                     "plane constant","plane linear"),cols):
    print("slack multiplier",name,sp.factor(slack(col).as_expr()))
```
