```python
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt, lcm, prod
from sympy import factorint, primerange

# The only covered masks with index 30 have both of these subquintets.
# Obtain the complete locally allowed factor classes, not just the
# classes of the four constant points tested in the previous run.
common = (0,1,4,19,29,30,33,38,46,52,53,55)
choices = [((30,38,46),29,2,55,3), ((19,30,33),1,3,55,2)]

@lru_cache(None)
def fac(n):
    assert n
    return tuple((int(p),int(k)) for p,k in factorint(abs(n)).items())
@lru_cache(None)
def sf(n):
    return (-1 if n<0 else 1)*prod(p for p,k in fac(n) if k%2)
def square(n):
    return n>=0 and isqrt(n)**2==n
def sqrtq(v):
    assert square(v.numerator) and square(v.denominator)
    return F(isqrt(v.numerator),isqrt(v.denominator))
def factors(J,i,j):
    a,b,c=J
    h,m=F(b-a,c-b),F(i-c,c-b)
    v=sqrtq((m*(1+m),(1+m)*(m+h+1),m*(m+h+1))[j-1])
    out=[]
    for w in (v,-v):
        if j==1:
            B,C=2*(m+w),-2*w*h-2*m*h-h-1-2*m-2*w
        elif j==2:
            B,C=2*(m+w),h+1
        else:
            B,C=2*(m-w),-h-1-2*m+2*w
        A=lcm(B.denominator,C.denominator)
        out.append((A,int(A*B),int(A*C)))
    return tuple(out)
def val(f,m,n):
    a,b,c=f
    return a*m*m+b*m*n+c*n*n
def resultant(f,g):
    a,b,c=f
    d,e,k=g
    return (a*k-c*d)**2-(a*e-b*d)*(b*k-c*e)
def classes(f,g):
    # For primitive (M,N), any common prime of f(M,N),g(M,N)
    # divides the homogeneous resultant. Also f*g/(lc(f)*lc(g))
    # is a square. Thus these are exhaustive, including both signs.
    u=f[0]*g[0]
    R=resultant(f,g)
    ds=[1]
    for p,k in fac(R*u):
        ds += [p*v for v in ds]
    return [(e,sf(u*e)) for d in ds for e in (d,-d)]
def coords(J,m,n):
    a,b,c=J
    d=c-b
    X1=(c-a)*n*n-2*d*m*n+d*m*m
    X2=(c-a)*n*n-d*m*m
    return X1,X2
def other_sq(J,i,m,n):
    a,b,c=J
    y,z=coords(J,m,n)
    return (c-b)*((c-i)*y*y+(i-b)*z*z)
def local(rows,forms,J,S):
    hist=[]
    for p,k in [(2,11),(3,6),(5,4),(7,4),(11,3),(13,2),(17,2),(19,2),
                (23,2),(29,2),(31,2)]+[(int(p),1) for p in primerange(37,161)]:
        mod=p**k
        sq={v*v%mod for v in range(mod)}
        allowed=[[0]*mod for _ in forms]
        for col in range(4):
            groups={}
            for j,row in enumerate(rows):
                e=row[col]
                groups[e]=groups.get(e,0) | 1<<j
            for e,word in groups.items():
                for v in sq:
                    allowed[col][e*v%mod] |= word
        possible=0
        allrows=(1<<len(rows))-1
        # The omitted common unit enters each homogeneous form squared.
        for inv,V in [(False,range(mod)),(True,range(0,mod,p))]:
            for v in V:
                m,n=(1,v) if inv else (v,1)
                bits=allrows
                for d,f in enumerate(forms):
                    bits &= allowed[d][val(f,m,n)%mod]
                    if not bits:
                        break
                if bits and all(other_sq(J,i,m,n)%mod in sq for i in S):
                    possible |= bits
        r=[row for i,row in enumerate(rows) if possible>>i&1]
        if len(r)!=len(rows):
            hist.append((mod,len(r)))
        rows=r
    return rows,hist

@lru_cache(None)
def chart(p):
    M=256 if p==2 else p**(3 if p<=7 else 2)
    R={x*x%M for x in range(M)}
    V={x*x%M for x in range(0,M,p)}
    return M,R,[(x,x*x%M) for x in R],[(x,x*x%M) for x in V]
def image(c,b):
    D=c*c-4*b
    places=[chart(p) for p in sorted({p for n in (b,D) for p,k in fac(n) if p<=101}|{2})]
    ds=[1]
    for p,k in fac(b):
        ds += [p*v for v in ds]
    out=[]
    for v in ds:
        for e in (v,-v):
            f=b//e
            if e<0 and f<0 and (c<=0 or D<0):
                continue
            if all(e%M in R or f%M in R or
                   any((e*x2+c*x+f)%M in R for x,x2 in A) or
                   any((e+c*x+f*x2)%M in R for x,x2 in B)
                   for M,R,A,B in places):
                out.append(e)
    return tuple(sorted(out))
def mini(c,b):
    g=1
    for p,k in fac(b):
        e=k//4
        if c:
            v,z=0,abs(c)
            while z%p==0:
                v+=1
                z//=p
            e=min(e,v//2)
        g*=p**e
    return c//g**2,b//g**4
def jac(f,g,d):
    a,b,c=f
    A,B,C=g
    return mini(d*(b*B-2*(a*C+c*A)),d*d*resultant(f,g))
@lru_cache(None)
def finite(c,b):
    D=c*c-4*b
    models={(c,b)}
    if D>0 and square(D):
        roots=(0,(-c+isqrt(D))//2,(-c-isqrt(D))//2)
        for t in roots:
            v,w=(t-z for z in roots if z!=t)
            models.add(mini(v+w,v*w))
    for a,B in sorted(models,key=lambda v:len(fac(v[1]))):
        K,L=image(a,B),image(-2*a,a*a-4*B)
        if len(K)*len(L)<8:
            return a,B,K,L
    return None

@lru_cache(None)
def torsion_bound(c,b):
    n=0
    check=[]
    for p in map(int,primerange(3,120)):
        if b*(c*c-4*b)%p==0:
            continue
        Q=[0]*p
        for y in range(p):
            Q[y*y%p]+=1
        order=1+sum(Q[x*(x*x+c*x+b)%p] for x in range(p))
        if gcd(n,order)!=n:
            check.append((p,order))
            n=gcd(n,order)
    return n,check

@lru_cache(None)
def quartic_points(f,g,d):
    c,b=jac(f,g,d)
    cert=finite(c,b)
    if not cert:
        return None
    limit,reductions=torsion_bound(c,b)
    points=[]
    count=0
    # Primitive (M,N) with N>=0, projective parameter infinity=(1,0).
    # If the smooth quartic has a rational point it is a torsor with
    # exactly #Jac(Q) points. Counting both signs exhausts it when
    # the reduction bound is attained.
    for height in range(1,151):
        for m,n in ([(1,0)] if height==1 else [])+[
            (m,height) for m in range(-height,height+1) if gcd(m,height)==1]+[
            (sign*height,n) for n in range(1,height) if gcd(height,n)==1 for sign in (-1,1)]:
            v=d*val(f,m,n)*val(g,m,n)
            if square(v):
                points.append((m,n))
                count+=1 if v==0 else 2
        if count==limit:
            return tuple(points),(c,b),cert,(limit,reductions)
        assert count<=limit, (c,b,count,limit)
    return None

for J,k,j,l,h in choices:
    quint=tuple(sorted((*J,k,l)))
    f,g=factors(J,k,j),factors(J,l,h)
    forms=(*f,*g)
    assert all(not square(b*b-4*a*c) for a,b,c in forms)  # no zero factors
    init=[(*u,*v) for u,v in product(classes(*f),classes(*g))]
    print("base",J,"extras",k,l,"factors",forms,"initial rows",len(init))
    for label,S in [("quintet alone",quint),("index-30 intersection",common)]:
        rows,steps=local(init,forms,J,S)
        print(label,"local cuts",steps,"rows",rows,flush=True)
        unhandled=[]
        allowed=set()
        seen=set()
        for row in rows:
            for i,jj in product(range(2),repeat=2):
                d=sf(row[i]*row[2+jj])
                r=quartic_points(f[i],g[jj],d)
                if r is None:
                    continue
                pts,model,cert,red=r
                key=(i,jj,d)
                if key not in seen:
                    print("  factors/twist",key,"Jac",model,"descent",cert,
                          "torsion bound and reductions",red,"all projective parameters",pts)
                    seen.add(key)
                for m,n in pts:
                    if all(sf(val(fr,m,n))==e for fr,e in zip(forms,row)) and all(
                            square(other_sq(J,i0,m,n)) for i0 in S):
                        allowed.add((m,n))
                break
            else:
                unhandled.append(row)
        slopes=set()
        const=set()
        for m,n in allowed:
            Y,Z=coords(J,m,n)
            if Y*Y==Z*Z:
                const.add((m,n))
            else:
                a,b,c=J
                x=F((c-b)*Y*Y,Z*Z-Y*Y)-b
                slopes.add(x)
        print(label,"unresolved rows",unhandled,"constant parameters",sorted(const),
              "finite x tested",list(map(str,sorted(slopes))),
              "COMPLETE" if not unhandled else "PARTIAL",flush=True)
        for x in slopes:
            p,d=x.as_integer_ratio()
            if p==0:
                a,q=0,55
            elif p>0:
                a,q=p*p,p*d
            else:
                continue
            hits=[(i,isqrt(a+q*i)) for i in range(56) if square(a+q*i)]
            print("  original positive-step test",a,q,hits,"win",len(hits)>=13)
```
