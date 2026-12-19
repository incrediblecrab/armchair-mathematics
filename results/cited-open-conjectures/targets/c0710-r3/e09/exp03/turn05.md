```python
from itertools import combinations
from functools import reduce
from fractions import Fraction
from math import gcd, prod, isqrt

U=(0,1,3,11,22,25,32,36,41,42,48,49,55)
B=(0,1,3,11,22,25,32,36)
p=17
def shape(A):
    a=min(A)
    g=reduce(gcd,(i-a for i in A))
    T=tuple(sorted((i-a)//g for i in A))
    return min(T,tuple(T[-1]-v for v in reversed(T)))
short=sorted((shape(A)[-1],A,shape(A)) for A in combinations(U,5))
print("minimum primitive five-diameter and all minimizers",[t for t in short if t[0]==short[0][0]])
squares={x*x%p for x in range(p)}
def affine(A):
    return [(a,q) for q in range(1,p) for a in range(p) if all((a+i*q)%p in squares for i in A)]
print("nonconstant square-compatible pairs mod 17 on genus-3 branch set alone",affine(B))
print("prefix counts",[len(affine(B[:k])) for k in range(1,9)])

c=11
K=17787000
e=tuple(sorted(-K//(c-i) for i in B if i!=c))
D=prod(c-i for i in B if i!=c)
h=isqrt(D//K)
Y0=isqrt(prod(-z for z in e))
assert D==K*h*h and Y0*h==K**3
S=[2,3,5,7,11,19,29,31]
P=[-1]+S
print("c,K,h,roots,P0 mod 17",c,K,h,e,(0,Y0%17),"branch reductions",[z%17 for z in e])

class Basis:
    def __init__(self): self.rows={}
    def add(self,x):
        while x:
            k=x.bit_length()-1
            if k not in self.rows:
                self.rows[k]=x
                return True
            x^=self.rows[k]
        return False

def xor(v): return reduce(int.__xor__,v,0)
def lc(v,p):
    assert v
    if p==-1: return int(v<0)
    k=0
    while v%p==0: k^=1; v//=p
    if p==2: return k+2*int(v%8 in (3,7))+4*int(v%8 in (3,5))
    return k+2*int(pow(v%p,(p-1)//2,p)==p-1)
def hil(a,b,p):
    if p==-1: return a&b
    j,k=a&1,b&1
    s,t=(a>>1)&1,(b>>1)&1
    if p==2: return (s&t)^(j&(b>>2))^(k&(a>>2))
    return (j&t)^(k&s)^((p%4==3)&j&k)
def branch(j):
    return [e[j]-z if z!=e[j] else prod(z-w for w in e if w!=z) for z in e]
rows=Basis()
n=len(e); L=len(P)
for v in P:
    d=1 if v==-1 else 3 if v==2 else 2
    target=3*d if v!= -1 else 3
    loc=Basis()
    def push(w):
        a=[lc(t,v) for t in w]
        if xor(a): return False
        return loc.add(sum(t<<(d*j) for j,t in enumerate(a)))
    branches=[j for j in range(n) if push(branch(j))]
    extra=[]
    def tryx(a,b=1):
        if len(loc.rows)==target: return
        w=[(a-b*z)*b for z in e]
        if 0 not in w and push(w): extra.append(str(Fraction(a,b)))
    if v!=-1:
        for i in range(100):
            tryx(i)
            if i: tryx(-i)
        for k in range(-4,25):
            if len(loc.rows)==target: break
            b=v**max(0,-k); A=v**max(0,k)
            for z in e:
                for i in range(1,65 if v==2 else 2*v+1):
                    if i%v: tryx(b*z+A*i,b)
    assert len(loc.rows)==target
    old=len(rows.rows)
    for row in loc.rows.values():
        a=[(row>>(j*d))%2**d for j in range(n)]
        rows.add(sum(hil(lc(t,v),a[j]^a[-1],v)<<(j*L+k)
                     for j in range(n-1) for k,t in enumerate(P)))
    print("place",v,"branch indices",branches,"extra x",extra,
          "constraint-rank increment",len(rows.rows)-old)
def globalbits(w):
    a=[]
    for t in w:
        b=int(t<0); t=abs(t)
        for j,r in enumerate(S,1):
            while t%r==0: t//=r; b^=1<<j
        assert isqrt(t)**2==t
        a.append(b)
    assert not xor(a)
    k=sum(t<<(j*L) for j,t in enumerate(a[:-1]))
    assert all(not ((k&r).bit_count()%2) for r in rows.rows.values())
    return k
rat=Basis()
for j in range(n): rat.add(globalbits(branch(j)))
tors=len(rat.rows)
rat.add(globalbits([-z for z in e]))
print("ambient, constraint rank, torsion image, with P0",6*L,len(rows.rows),tors,len(rat.rows))

# Recover the tangent digit from the transverse divisors without Jacobian arithmetic.
# In F_17[X]/u, (2v)H = (u_B-u_A)/17; the trace of X^j H/u'
# is the top coefficient of X^j H reduced modulo u.
import sympy as sp
X=sp.symbols('X')
def fp(a): return sp.Poly(sum(t*X**i for i,t in enumerate(a)),X,modulus=17)
ub=[217,285,91,1]; ua=[81,166,74,1]; vb=[104,34,108]
u=fp(ub); V=fp(vb); du=fp([(b-a)//17 for b,a in zip(ub,ua)])
assert sp.gcd(u,u.diff()).degree()==sp.gcd(u,V).degree()==0
H=(du*sp.invert(2*V,u))%u
vec=[int(((fp([0,1])**i*H)%u).nth(2))%17 for i in range(3)]
print("H ascending", [int(H.nth(i))%17 for i in range(3)],"log digit",vec,
      "unit annihilator reduction",(vec[1],-vec[0]%17,0),
      "differential coefficient at the two disk centers",
      [vec[1]*pow(2*s*Y0,-1,17)%17 for s in (1,-1)])
```
