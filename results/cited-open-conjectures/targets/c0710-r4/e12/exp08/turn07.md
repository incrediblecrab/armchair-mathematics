```python
from math import prod, comb
from itertools import combinations
from functools import lru_cache
from sympy import Poly, symbols, factorint

R = (0,361,576,676,729)
P = sorted({int(p) for r,s in combinations(R,2) for p in factorint(s-r)})
G = [-1]+P
L = len(G)
T = [tuple(t-r if r!=t else prod(t-s for s in R if s!=t) for r in R) for t in R]
D = tuple(936-r for r in R)
assert prod(D)==3229200**2

def insert(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:
            B[k]=v
            return True
        v^=B[k]
    return False

def reduce(B,v):
    for k in sorted(B,reverse=True):
        if v>>k&1:
            v^=B[k]
    return v

# Independent descent matrix: retain ALL five coordinates and explicitly
# impose the product-square relation on each signed-prime exponent.
E={}
for j in range(L):
    insert(E,sum(1<<(i*L+j) for i in range(5)))
for p in [0]+P:
    w = 1 if not p else 3 if p==2 else 2
    dim = 2 if not p else 6 if p==2 else 4
    @lru_cache(None)
    def loc(x):
        assert x
        if not p:
            return int(x<0)
        e=0
        while x%p==0:
            e^=1
            x//=p
        if p==2:
            return e+2*int(x%8 in (3,7))+4*int(x%8 in (3,5))
        return e+2*int(pow(x%p,(p-1)//2,p)!=1)
    def vec(row):
        return sum(loc(z)<<(w*i) for i,z in enumerate(row))
    B={}
    basis=[]
    for i,row in enumerate(T):
        if insert(B,vec(row)):
            basis.append(("T",R[i]))
    def test(a,d=1):
        row=[(a-d*r)*d for r in R]
        if all(row) and loc(prod(row))==0 and insert(B,vec(row)):
            basis.append(("x",a,d))
    if not p:
        for a,b in zip(R,R[1:]):
            test(a+b,2)
    else:
        for x in range(-64,65):
            if len(B)<dim:
                test(x)
        for k in range(10):
            if len(B)==dim:
                break
            for r in R:
                for j in range(1,max(p,32)):
                    if j%p and len(B)<dim:
                        test(r+j*p**k)
                    if j%p and len(B)<dim:
                        test(r-j*p**k)
        if p==2:
            for d in (4,16,64):
                for a in range(1,64,2):
                    if len(B)<dim:
                        test(a,d)
        if p>2 and len(B)<dim:
            for s in range(p):
                for t in range(1,p):
                    if pow((s*s-4*t)%p,(p-1)//2,p)!=p-1:
                        continue
                    row=[r*r+s*r+t for r in R]
                    if loc(prod(row))==0 and insert(B,vec(row)):
                        basis.append(("quadratic",s,t))
                if len(B)==dim:
                    break
    assert len(B)==dim
    cols=[reduce(B,loc(g)<<(w*i)) for i in range(5) for g in G]
    for k in range(5*w):
        insert(E,sum(((v>>k)&1)<<i for i,v in enumerate(cols)))
    print("place, local basis, total constraint rank:",p or "real",basis,len(E))

def glob(x):
    v=int(x<0)
    x=abs(x)
    for i,p in enumerate(P,1):
        while x%p==0:
            v^=1<<i
            x//=p
    assert x==1
    return v

span={}
for row in T+[D]:
    v=sum(glob(a)<<(L*i) for i,a in enumerate(row))
    assert all(not ((c&v).bit_count()%2) for c in E.values())
    insert(span,v)
assert len(span)==5*L-len(E)==5
print("five-coordinate kernel exactly torsion plus D; D squareclasses:",
      tuple(prod(g for j,g in enumerate(G) if glob(z)>>j&1) for z in D))

# Independently recover the multiples WITHOUT Cantor addition. Interpolate
# A(X)-W*B(X) vanishing at least n times at P, where X=U-936. The two
# residual zeros, reflected under W -> -W, represent n[P-infinity].
M=11**4
X=symbols('X')
F=Poly(prod(X-r for r in R),X)
F0=Poly(prod(X+936-r for r in R),X)
def ring(u):
    u0,u1,_=u
    def add(a,b):
        return ((a[0]+b[0])%M,(a[1]+b[1])%M)
    def sc(a,k):
        return (a[0]*k%M,a[1]*k%M)
    def mul(a,b):
        h=a[1]*b[1]
        return ((a[0]*b[0]-u0*h)%M,(a[1]*b[0]+a[0]*b[1]-u1*h)%M)
    def inv(a):
        c=((a[0]-u1*a[1])%M,-a[1]%M)
        d=mul(c,a)
        assert not d[1]
        return sc(c,pow(d[0],-1,M))
    def ev(coeff,z):
        v=(0,0)
        for a in reversed(coeff):
            v=add(mul(v,z),(a,0))
        return v
    return add,sc,mul,inv,ev

def multiple(n):
    f=[int(F0.nth(i))%M for i in range(n)]
    y=[3229200%M]
    for i in range(1,n):
        y.append((f[i]-sum(y[j]*y[i-j] for j in range(1,i)))*pow(2*y[0],-1,M)%M)
    a,b=(n+1)//2,(n-3)//2
    mat=[[y[i-j] for j in range(b)]+[-y[i-b]%M] for i in range(a+1,n)]
    for j in range(b):
        k=next(i for i in range(j,b) if mat[i][j]%11)
        mat[j],mat[k]=mat[k],mat[j]
        e=pow(mat[j][j],-1,M)
        mat[j]=[z*e%M for z in mat[j]]
        for i in range(b):
            if i!=j:
                t=mat[i][j]
                mat[i]=[(v-t*h)%M for v,h in zip(mat[i],mat[j])]
    bb=[row[-1] for row in mat]+[1]
    aa=[sum(y[i-j]*bb[j] for j in range(min(i,b)+1))%M for i in range(a+1)]
    A=Poly(sum(v*X**i for i,v in enumerate(aa)),X)
    B=Poly(sum(v*X**i for i,v in enumerate(bb)),X)
    H=F0*B**2-A**2
    assert H.degree()==n+2 and H.LC()==1 and all(H.nth(i)%M==0 for i in range(n))
    c0,c1=(int(H.nth(i)) for i in (n,n+1))
    u=((c0-936*c1+936**2)%M,(c1-2*936)%M,1)
    add,sc,mul,inv,ev=ring(u)
    z=(-936,1)
    v=sc(mul(ev(aa,z),inv(ev(bb,z))),-1)
    return u,v

u,v=multiple(5)
h,k=multiple(13)
print("Hermite-interpolated 5D,13D mod 14641:",(u,v),(h,k))
assert (u,v)==((2612,10945,1),(5901,9582))
assert (h,k)==((2766,1507,1),(4834,13564))

# Work in the unramified quadratic algebra, matching each root of u to
# the root of h in its disk. Integrate the Taylor series through degree 3
# in the displacement: all later integrated terms vanish modulo 11^4.
add,sc,mul,inv,ev=ring(u)
z=(0,1)
end=z
for _ in range(3):
    end=add(end,sc(mul(ev(h,end),inv(add(sc(end,2),(h[1],0)))),-1))
assert ev(h,end)==(0,0)
d=add(end,sc(z,-1))
assert all(a%11==0 for a in d)
w=ev(v,z)
assert all(a%11==0 for a in add(ev(k,end),sc(w,-1)))
ff=[int(F.nth(i)) for i in range(6)]
iw=inv(w)
if2=mul(iw,iw)
A=mul(ev([i*ff[i] for i in range(1,6)],z),if2)
B=mul(ev([comb(i,2)*ff[i] for i in range(2,6)],z),if2)
alpha=sc(A,-pow(2,-1,M))
beta=add(sc(mul(A,A),3*pow(8,-1,M)),sc(B,-pow(2,-1,M)))
d2=mul(d,d)
d3=mul(d,d2)
I=mul(iw,add(d,add(sc(mul(alpha,d2),pow(2,-1,M)),
                     sc(mul(beta,d3),pow(3,-1,M)))))
J=add(mul(z,I),mul(iw,add(sc(d2,pow(2,-1,M)),sc(mul(alpha,d3),pow(3,-1,M)))))
def trace(a):
    return (2*a[0]-u[1]*a[1])%M
i,j=trace(I),trace(J)
assert (i%121,j%121)==(110,55)
b=-(j//11)*pow(i//11,-1,1331)%1331
assert (b*i+j)%M==0
print("matched root displacement mod 14641:",d)
print("traced integrals of 8D mod 14641:",i,j)
print("annihilator normalized to c=1: b mod 1331 =",b)
```
