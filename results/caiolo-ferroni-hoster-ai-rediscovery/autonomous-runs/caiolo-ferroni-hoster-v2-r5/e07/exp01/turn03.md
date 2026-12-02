```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, gcd
from collections import Counter
from time import monotonic
from sympy import Poly, symbols, ZZ
from sympy.polys.euclidtools import dup_discriminant

@cache
def Q(n,k,q):
    if not k or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

@cache
def span(j,k,s):
    N=(s**j-1)//(s-1)
    if k<j or k>N: return 0
    return comb(N,k)-sum(Q(j,h,s)*span(h,k,s) for h in range(j))

@cache
def adm(j,k,e,s):
    return sum(Q(j,h,s)*span(h,k,s) for h in range(max(0,k-e+1),min(j,k)+1))

@cache
def L(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))

def rows(n):
    return [[0]*(i//2+1) for i in range(n)]

def add(row,p,m):
    for i,c in enumerate(p): row[i]+=c*m

def finish(R,dual):
    n=len(R)
    g=[0]*((n-dual)//2+1)
    for h,row in enumerate(R):
        d=n-h
        for j,c in enumerate(L(d-dual)):
            z=c if d%2 else -c
            for i,v in enumerate(row): g[i+j]+=z*v
    return tuple(g)

@cache
def lower(f,k,q):
    if not f+k: return (1,)
    R=rows(f+k)
    for p in range(f+1):
        for h in range(k+1):
            if (p,h)!=(f,k): add(R[p+h],lower(p,h,q),Q(f,p,q)*comb(k,h))
    return finish(R,0)

def gamma(a,b,q,s):
    U=[]
    for j in range(b+1):
        R=rows(a+j)
        for f in range(a):
            cf=Q(a,f,q)
            for k in range(a+j-f):
                m=adm(j,k,a-f,s)
                if m: add(R[f+k],lower(f,k,q),cf*m)
        for h,p in enumerate(U): add(R[a+h],p,Q(j,h,s))
        U.append(finish(R,int(j==b)))
    return U[-1]

def interpolate(vals,start=0):
    col=list(vals)
    c=[]
    while col:
        v,m=divmod(col[0],factorial(len(c)))
        assert m==0
        c.append(v)
        col=[v-u for u,v in zip(col,col[1:])]
    z=[]
    for i in reversed(range(len(c))):
        j=i+start
        z=([c[i]-j*z[0]]+[x-j*y for x,y in zip(z,z[1:])]+[z[-1]]
           if z else [c[i]])
    while z and not z[-1]: z.pop()
    return z

def coefficients(a,b):
    D=comb(a,2)
    K=factorial(a+b-1)
    base=1<<256
    cols=zip(*(gamma(a,b,z,base) for z in range(D+1)))
    out=[]
    for col in cols:
        T={}
        for p,w in enumerate(interpolate(col)):
            w*=K
            h=0
            while w:
                c=w%(base)
                if c>=base//2: c-=base
                if c: T[p,h]=c
                w=(w-c)//base
                h+=1
        out.append(T)
    assert [sum(c*5**p*7**h for (p,h),c in T.items()) for T in out]==[
        K*x for x in gamma(a,b,5,7)]
    return out

def hull(T):
    top={}
    for p,h in T: top[p]=max(h,top.get(p,-1))
    out=[]
    for P in sorted(top.items()):
        while len(out)>=2:
            (p,h),(q,k)=out[-2:]
            if (k-h)*(P[0]-q)>(P[1]-k)*(q-p): break
            out.pop()
        out.append(P)
    return out

Y=symbols('y')
def aspoly(c):
    return Poly.from_list(list(reversed(c)),Y,domain=ZZ)

def ascending(P):
    return tuple(map(int,reversed(P.all_coeffs())))

def evalpoly(c,v):
    z=0
    for a in reversed(c): z=z*v+a
    return z

def variations(c):
    s=[v>0 for v in c if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

def shift1(c):
    z=[]
    for w in reversed(c):
        z=[w+z[0]]+[a+b for a,b in zip(z,z[1:])]+[z[-1]] if z else [w]
    return z

root_methods=Counter()
@cache
def npositive(c):
    c=list(c)
    while c and not c[0]: c.pop(0)
    assert c
    if not variations(c):
        root_methods["Descartes"]=root_methods["Descartes"]+1
        return 0
    if evalpoly(c,1) and not variations(shift1(c)) and not variations(shift1(c[::-1])):
        root_methods["two Descartes intervals"]+=1
        return 0
    root_methods["exact isolations"]+=1
    return sum(m for _,m in aspoly(c).intervals(inf=0))

def discr_at(rows,y):
    desc=[evalpoly(c,y) for c in reversed(rows)]
    if not desc[0]:
        if not desc[1]: return 0
        return desc[1]**2*int(dup_discriminant(desc[1:],ZZ))
    return int(dup_discriminant(desc,ZZ))

def prepare(face,v):
    # q=lambda*z^u, s=z^v. Across this edge D_i is affine in i.
    # After t -> lambda^(-k)*t and removing a monomial, only y=lambda^v occurs.
    d=len(face)-1
    residue=(min(face[1])-min(face[0]))%v
    k=min((k for k in range(-65,66) if k%v==residue),
          key=lambda k:max(max(c)-i*k for i,c in enumerate(face))
                       -min(min(c)-i*k for i,c in enumerate(face)))
    low=min(min(c)-i*k for i,c in enumerate(face))
    polys=[]
    for i,c in enumerate(face):
        P={}
        for p,w in c.items():
            n,m=divmod(p-i*k-low,v)
            assert m==0
            P[(n,)]=w
        polys.append(Poly.from_dict(P,Y,domain=ZZ))
    common=polys[0]
    for P in polys[1:]: common=common.gcd(P)
    common=common.mul_ground(gcd(*(int(P.content()) for P in polys))//int(common.content()))
    assert not npositive(ascending(common))
    return tuple(ascending(P.exquo(common)) for P in polys),k,low

stats=Counter()
issues=[]
example=None
max_interp=0
start=monotonic()
for r in range(5,16):
    for a in range(2,r-1):
        b=r-a
        T=coefficients(a,b)
        tops=[hull(t) for t in T]
        slopes=sorted({Fraction(h-k,q-p) for H in tops
                       for (p,h),(q,k) in zip(H,H[1:]) if h>k})
        for sl in slopes:
            u,v=sl.numerator,sl.denominator
            D=[max(u*p+v*h for p,h in H) for H in tops]
            faces=[{p:c for (p,h),c in T[i].items() if u*p+v*h==D[i]}
                   for i in range(len(T))]
            assert all(2*y>=x+z for x,y,z in zip(D,D[1:],D[2:]))
            i=0
            while i<len(T)-1:
                j=i+1
                while j+1<len(T) and D[j+1]-D[j]==D[j]-D[j-1]: j+=1
                R,k,lo=prepare(faces[i:j+1],v)
                m=j-i
                assert not npositive(R[0]) and not npositive(R[-1])
                # All-negative at y=1 was tested previously; verify again
                # by exact rational Sturm count including the degree.
                E=aspoly(tuple(sum(c) for c in R))
                assert E.degree()==m and E.sqf_part().degree()==m and int(E.count_roots(-float('inf'),0))==m
                M=(2*m-2)*max(map(lambda c:len(c)-1,R))
                max_interp=max(max_interp,M)
                disc=interpolate([discr_at(R,y) for y in range(1,M+2)],1)
                assert disc and evalpoly(disc,M+2)==discr_at(R,M+2)
                np=npositive(tuple(disc))
                stats[m,np]+=1
                if np:
                    issues.append((a,b,u,v,i,j,R,ascending(aspoly(disc).sqf_part())))
                    print("positive discriminant wall parameter",
                          (a,b,u,v,i,j),aspoly(disc).intervals(inf=0),flush=True)
                if m>=3 and (example is None or (m,len(disc))>example[0]):
                    example=((m,len(disc)),(a,b,u,v,i,j,k,lo),R,
                             (len(disc)-1,variations(disc),variations(shift1(disc)),
                              variations(shift1(disc[::-1]))))
                i=j
    print("rank",r,"unfolded edges",sum(stats.values()),"possible collisions",len(issues),
          "max interpolation degree bound",max_interp,"seconds",round(monotonic()-start,1),flush=True)

print("edges by (degree, positive discriminant zeros with multiplicity)",sorted(stats.items()))
print("positivity check methods for distinct polynomials",root_methods)
print("example: (degree, discriminant length), (a,b,u,v,i,j,k,lo), "
      "rows ascending in y, (disc degree, Descartes raw/shift/reciprocal shift)",example)
print("first unresolved collision",issues[:1])
```
