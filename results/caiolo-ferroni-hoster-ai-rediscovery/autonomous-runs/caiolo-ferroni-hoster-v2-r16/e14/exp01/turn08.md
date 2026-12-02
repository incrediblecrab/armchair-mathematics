```python
from functools import cache
from math import comb, prod
import sympy as sp
from sympy.polys.rings import ring

# Remaining rank-six cell: e=2, n=m-d=1, d>=6.
# Compute actual polynomials, without digit packing or interpolation.
S,s = ring("s",sp.ZZ)
p=2+s
q=p**2
one,zero=S.one,S.zero

@cache
def gb(v,n,k):
    if not 0<=k<=n: return zero
    if not k: return one
    return gb(v,n-1,k-1)+v**k*gb(v,n-1,k)

@cache
def J(g):
    return tuple((-1)**i*comb(g-i,i) for i in range(g//2+1))

@cache
def F(j,b,k):
    r=j+k
    if not r: return (one,)
    out=[zero]*(r//2+1)
    for h in range(j+1):
        for v in range(min(b,h)+1):
            N=gb(p,b,v)*sum((-1)**i*p**comb(i,2)*gb(p,b-v,i)*gb(q,j-v-i,h-v-i)
                            for i in range(min(b-v,h-v)+1))
            for l in range(min(k,r-1-h)+1):
                g=r-h-l
                mult=(-1)**(g+1)*N*gb(p,k,l)*p**((b-v)*l)
                for i,x in enumerate(F(h,v,l)):
                    for t,y in enumerate(J(g)):
                        out[i+t]+=mult*x*y
    return tuple(out)

@cache
def local(j,b,k):
    g=6-j-k
    h=[zero]*3
    for i,x in enumerate(F(j,b,k)):
        for t,y in enumerate(J(g-1)):
            h[i+t]+=(-1)**(g+1)*x*y
    return h

def raw(d0=6):
    # Terms in U=p^(d-d0), with U^2=q^(d-d0) exactly.
    G=[[zero for _ in range(11)] for _ in range(3)]
    for k in (0,1):
        for j in range(6-k):
            for a in range(j+1):
                z=(gb(p,a+k,k)*prod(p**i-1 for i in range(a+k+1,6))*
                   prod(q**i-1 for i in range(j-a+1,6))*prod(p**(1-i)-1 for i in range(k)))
                vals=[zero]*3
                for b in range(a+1):
                    w=(-1)**(a-b)*p**(comb(a-b,2)+(d0-b)*k)*gb(p,a,b)
                    for i,c in enumerate(local(j,b,k)):
                        vals[i]+=w*c
                poly=[zero]*k+[one]
                for i in range(j):
                    deg,c=(1,p**(d0-i)) if i<a else (2,q**(d0-i))
                    new=[-v for v in poly]+[zero]*deg
                    for t,v in enumerate(poly): new[t+deg]+=c*v
                    poly=new
                for i in range(3):
                    w=vals[i]*z
                    for t,v in enumerate(poly):
                        G[i][t]+=w*v
    return G

def mul(a,b):
    h=[zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            h[i+j]+=x*y
    return h

def shift(form,d):
    # Replace U by p^(d-6)*(1+u); u=0 is the point d, u>=0 covers the tail.
    polys=[f*p**((d-6)*i) for i,f in enumerate(form)]
    return [sum(comb(i,j)*polys[i] for i in range(j,len(polys)))
            for j in range(len(polys))]

def negatives(f):
    return sum(int(a)<0 for a in f.values())

A,B,C=raw()
scale=prod((2**i-1)*(4**i-1) for i in range(1,6))
base=tuple(sum(int(f.get((0,),0)) for f in g)//scale for g in (A,B,C))
assert base==(23957864448,109044062208,39212046976)
b2,ac=mul(B,B),mul(A,C)
for u,v in ((1,4),(3,16)):
    f=[u*x-v*y for x,y in zip(b2,ac)]
    for d in range(6,23):
        h=shift(f,d)
        point=negatives(h[0])
        tail=sum(negatives(x) for x in h)
        print("(u,v,d) =", (u,v,d),"negative coefficients at point / on tail",point,tail,
              "base constant strictly positive",h[0].get((0,),0)>0,flush=True)
        if point:
            poly=sp.Poly(h[0].as_expr(),s.as_expr(),domain=sp.ZZ)
            brackets=poly.intervals(inf=0)
            print("  s=p-2 nonnegative root brackets with multiplicities:",brackets,flush=True)
            end=int(brackets[-1][0][1])+4 if brackets else 3
            for P in sp.primerange(2,end+1):
                if poly.eval(P-2)<0:
                    sc=prod((P**i-1)*(P**(2*i)-1) for i in range(1,6))
                    values=tuple(sum(int(f.as_expr().subs(s.as_expr(),P-2))*P**((d-6)*i)
                                     for i,f in enumerate(g))//sc for g in (A,B,C))
                    print("  field with failed inequality",(P,d+1,d,2,6),
                          "gamma",values,"Delta",values[1]**2-4*values[0]*values[2],flush=True)
                    break
        if not tail: break

# Within the same family, take the full dense geometry d=m=R.
# Compute rank-five and rank-six leading terms to test whether the
# uniform lower bounds B^2/(AC)>=9,16/3 are optimal as q increases.
for r in (5,6):
    flag=[]
    for mask in range(1<<(r-1)):
        z,top=one,r
        for i in range(r-1,0,-1):
            if mask & (1<<(i-1)):
                z*=gb(s,top,i)
                top=i
        flag.append(z)
    def beta(t):
        return sum((-1)**((t^m).bit_count())*flag[m] for m in range(t+1) if m&t==m)
    g=[zero]*3
    for m in range(1<<(r-2)):
        if not (m & (m<<1)):
            g[m.bit_count()]+=beta(((1<<(r-1))-1)^m)
    lead=[(v.degree(),int(v.LC)) for v in g]
    a,b,c=(v[1] for v in lead)
    assert 2*lead[1][0]==lead[0][0]+lead[2][0]
    print("full PG, r =",r,"(q-degree,leading coefficient) of A,B,C",lead,
          "limit B^2/(4AC)",sp.Rational(b*b,4*a*c))
```
