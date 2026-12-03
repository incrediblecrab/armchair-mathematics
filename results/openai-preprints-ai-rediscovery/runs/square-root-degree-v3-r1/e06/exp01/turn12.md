```python
from math import comb, factorial, isqrt
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product

# Fixed p, q -> infinity. Weight the p-block by lambda*sqrt(q).
# For a row class C use its actual gain envelope, not E|Z+lambda*S_p|:
#    H_C(lambda) = E max_{u in C} (m_u Z + lambda b_u).
# m_u,b_u are the row mean and aligned singleton sum. If j is the
# highest varying small-block Newton order, all rows lie in ONE class
# modulo polynomials of degree <=j. A mixed supported profile costs at
# least (0.665+j*lambda^2)*q for sufficiently large q by the two-prime
# argument. This refinement matters when a low-degree ternary difference
# exists but its compatible Boolean rows cannot carry both gains.

step=512
D=2**30
K=6*step
L=2*D*step**2
tail=(L+10**7-1)//10**7
assert sum(F(18**i,factorial(i)) for i in range(41))>10**7
dens=[]
for h in range(K):
    y=F(h*h,2*step**2)
    s=z=F(1)
    for i in range(1,33):
        z=z*y/i
        s+=z
    v=F(798*D,1000)/s
    dens.append((v.numerator+v.denominator-1)//v.denominator)
excess=[tail]*(K+1)
mass=0
for h in reversed(range(K)):
    excess[h]=excess[h+1]+2*mass+dens[h]
    mass+=dens[h]
# excess[min(K,floor(x*step))]/L >= E|Z+x|-x for every x>=0.

def cap(p):
    N=1<<p
    a=sum(comb(p,k)*abs(p-2*k) for k in range(p+1))
    b=0
    d=(a*a-1)//(N*N)
    for k in range(p//2,-1,-1):
        v=p-2*k
        w=comb(p,k)*(1 if v==0 else 2)
        a-=w*v
        b+=w
        if b<N:
            d=max(d,(a*a-1)//(N*N-b*b))
    return d

def newton(v):
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return out

def axis(p):
    if p in (3,9):
        return p
    return max(r for r in range(2,p+2)
               if all(r%i for i in range(2,isqrt(r)+1)))-1

def required(k,den,upper,h):
    sq=max(0,upper)**2
    if 1000*sq<999*den**2 or sq*step**2<k*h*h*den**2:
        return 0
    assert h
    return ((200*sq-133*den**2)*step**2)//(200*den**2*h*h)+1

def hull(points):
    # Return slope jumps and absolute abscissae of breakpoints for
    # max(m*x+b); at lambda>0 all abscissae scale by lambda.
    best={}
    for m,b in points:
        best[m]=max(b,best.get(m,b))
    ms=[]; bs=[]; cross=[]
    for m,b in sorted(best.items()):
        while ms:
            s=F(bs[-1]-b,m-ms[-1])
            if not cross or s>cross[-1]:
                break
            ms.pop(); bs.pop(); cross.pop()
        if ms:
            cross.append(s)
        ms.append(m); bs.append(b)
    return max(bs),tuple((y-x,abs(s.numerator),s.denominator)
                         for x,y,s in zip(ms,ms[1:],cross))

def class_test(p,j,T):
    w=[comb(p,k) for k in range(p+1)]
    groups=defaultdict(set)
    for u in product((0,1),repeat=p+1):
        key=tuple(newton(u)[j+1:])
        m=sum(c*(2*x-1) for c,x in zip(w,u))
        b=sum(c*(p-2*k)*(2*x-1) for k,(c,x) in enumerate(zip(w,u)))
        groups[key].add((m,b))
    k=axis(p); den=2*(1<<p)*L
    hs={hull(C) for C in groups.values()
        if len({m for m,b in C})>=2 and max(b for m,b in C)>0}
    bad=[]
    for B,jumps in hs:
        for h in range(T*step):
            # E max(m Z+lambda b) =
            # lambda*max b + (1/2) sum jump*(E|Z+lambda*s|-|lambda*s|).
            # Evaluate at the RIGHT endpoint: the actual gate's oriented
            # gain is nondecreasing, even if this particular hull is not.
            u=(h+1)*2*B*(L//step)+sum(
                jump*excess[min(K,(h+1)*a//d)] for jump,a,d in jumps)
            if required(k,den,u,h)>j:
                bad.append((h,B,jumps))
                break
    return len(hs),bad

passed=[]; left=[]; refined=[]
for p in range(2,101):
    N=1<<p; k=axis(p)
    w=[(p-2*i,comb(p,i)*(1 if p==2*i else 2)) for i in range(p//2+1)]
    mu=sum(v*c for v,c in w)
    assert mu**2<k*N*N
    T=1
    while (N+T*mu)**2>=T*T*k*N*N:
        T*=2
    # For every lambda>=T, 1+lambda*mu/N < lambda*sqrt(k).
    if p<10:
        jlo=min(max(i for i,x in enumerate(newton(u)) if x)
                for u in product((-1,0,1),repeat=p+1) if min(u)!=max(u))
    else:
        jlo=cap(p)+1  # Turn 10: no nonconstant ternary sequence below this
    need=0
    for h in range(T*step):
        upper=(h+1)*mu*(L//step)+sum(c*excess[min(K,(h+1)*v)] for v,c in w)
        need=max(need,required(k,N*L,upper,h))
    unresolved=[]
    if jlo<need and p<=12:
        for j in range(jlo,min(need,p+1)):
            count,bad=class_test(p,j,T)
            refined.append((p,j,count,len(bad)))
            if bad:
                unresolved.append((j,bad[0]))
    elif jlo<need:
        unresolved.append(("uncertified mixed orders",jlo,need-1))
    if unresolved:
        left.append((p,unresolved))
    else:
        passed.append(p)
print("All sufficiently large q excluded for fixed p in:",passed)
print("Refinements (p,mixed order,distinct eligible hulls,unresolved hulls):",refined)
print("Unresolved:",left)
```
