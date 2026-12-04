```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import factorial, prod

n,q = 64,2016
shapes = [(13,11,8,6,6,5,4,3,3,2,1,1,1),
          (14,11,8,6,5,4,4,3,3,2,1,1,1,1), (8,)*8]
fac = [factorial(i) for i in range(100)]
def beta(p):
    return tuple(a+len(p)-1-i for i,a in enumerate(p))
@cache
def dim(b):
    s=sum(b)-len(b)*(len(b)-1)//2
    v,r=divmod(fac[s]*prod(x-y for x,y in combinations(b,2)),prod(fac[x] for x in b))
    assert not r
    return v
@cache
def chi(b,c):
    if not c:
        return dim(b)
    ans=0
    for i,x in enumerate(b):
        y=x-c[0]
        if y>=0 and y not in b:
            bb=tuple(sorted(b[:i]+b[i+1:]+(y,),reverse=True))
            ans+=(-1)**sum(y<t<x for t in b)*chi(bb,c[1:])
    return ans
@cache
def size(c):
    return fac[n]//(fac[n-sum(c)]*prod(d**m*fac[m] for d,m in Counter(c).items()))
def omega(p,c):
    b=beta(p)
    v,r=divmod(size(c)*chi(b,c),dim(b))
    assert not r
    return v

types=[(),(3,),(2,2),(5,),(4,2),(3,3),(7,),(6,2),(5,3),(4,4),(9,)]
G=[[omega(p,c) for p in shapes] for c in types]
def bez(a,b):
    if a and b%a==0:
        return abs(a), (1 if a>0 else -1), 0
    s,t,u,v=1,0,0,1
    while b:
        h=a//b
        a,b,s,u,t,v=b,a-h*b,u,s-h*u,v,t-h*v
    return (a,s,t) if a>0 else (-a,-s,-t)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def subtract(x,a,y):
    return [t-a*s for t,s in zip(x,y)]
def gs(L):
    star=[]
    for v in L:
        h=list(map(F,v))
        for t in star:
            h=subtract(h,dot(v,t)/dot(t,t),t)
        star.append(h)
    return star
def reduce_solution(v,L):
    if not L:
        return v
    j=1
    while j<len(L):
        star=gs(L[:j])
        for h in range(j-1,-1,-1):
            L[j]=subtract(L[j],round(dot(L[j],star[h])/dot(star[h],star[h])),L[h])
        t=star[-1]
        norm=dot(t,t)
        perp=subtract(list(map(F,L[j])),dot(L[j],t)/norm,t)
        for u in star[:-1]:
            perp=subtract(perp,dot(L[j],u)/dot(u,u),u)
        if dot(perp,perp)>=(F(3,4)-(dot(L[j],t)/norm)**2)*norm:
            j+=1
        else:
            L[j],L[j-1]=L[j-1],L[j]
            j=max(1,j-1)
    for h,t in reversed(list(zip(L,gs(L)))):
        v=subtract(v,round(dot(v,t)/dot(t,t)),h)
    return v

def sharp(I):
    m=len(I)
    A=[G[i]+[int(j==h) for h in range(m)] for j,i in enumerate(I)]
    j=0
    for col in range(3):
        k=next((k for k in range(j,m) if A[k][col]),None)
        if k is None:
            continue
        A[j],A[k]=A[k],A[j]
        for k in range(j+1,m):
            a,b=A[j][col],A[k][col]
            if b:
                g,u,v=bez(a,b)
                h,l=A[j],A[k]
                A[j]=[u*x+v*y for x,y in zip(h,l)]
                A[k]=[-(b//g)*x+(a//g)*y for x,y in zip(h,l)]
        j+=1
    h=A[j-1]
    if h[:2]!=[0,0] or not h[2] or 108%h[2]:
        return
    a=reduce_solution([x*(108//h[2]) for x in h[3:]],[v[3:] for v in A[j:]])
    assert [dot(a,c) for c in zip(*(G[i] for i in I))]==[0,0,108]
    return a

candidates=[]
for m in (4,5,6):
    for J in combinations(range(len(types)-1),m-1):
        I=J+(len(types)-1,)
        a=sharp(I)
        if a is not None:
            terms=tuple((types[i],x) for i,x in zip(I,a) if x)
            candidates.append((sum(1+len(str(abs(x))) for c,x in terms),
                               len(terms),max(map(abs,a)),terms))
assert candidates
terms=min(candidates)[-1]
k=sum(a*size(c) for c,a in terms)
def theta(p):
    return sum(a*omega(p,c) for c,a in terms)
print("Sharp statistic, fixed points omitted:",terms,flush=True)
print("Class sizes and the three eigenvalues:",
      [(c,size(c),g) for c,g in zip(types,G) if c in dict(terms)])
print("k",k,"r",k%q,"theta",[theta(p) for p in shapes],flush=True)
assert k%q==108 and [theta(p) for p in shapes]==[0,0,108]

# Instantiate the unrestricted LP row, once per transpose orbit; the
# coefficient of its nontrivial orbit weight is q*theta(lambda)^2.
def zero_parts(rem,cap,p=(),content=0):
    if not rem:
        if content==0:
            yield p
        return
    i=len(p)
    for d in range(min(rem,cap),0,-1):
        yield from zero_parts(rem-d,d,p+(d,),content+d*(d-1)//2-i*d)
def transpose(p):
    return tuple(sum(a>=j for a in p) for j in range(1,p[0]+1))
def rep(p):
    return max(p,transpose(p))
new=[F(101,112),F(269,3024),F(53,6048)]
old=[F(1514831,1605632),F(808277,14450688),F(1,8192)]
mass={rep(p):(a,b) for p,a,b in zip(shapes,old,new)}
lhs0=lhs1=0
orbits=shapecount=nonzero=0
for p in zero_parts(n,n):
    shapecount+=1
    if rep(p)!=p:
        continue
    orbits+=1
    row=q*theta(p)**2
    nonzero+=bool(row)
    a,b=mass.get(p,(0,0))
    lhs0+=row*a
    lhs1+=row*b
    if orbits%100==0:
        chi.cache_clear()
        dim.cache_clear()
rhs=108*(q-108)
print("zero-content shapes, orbits, nonzero row coefficients:",shapecount,orbits,nonzero)
print("old LHS, RHS, new LHS:",lhs0,rhs,lhs1,"old gap",rhs-lhs0)
assert lhs0<rhs==lhs1

# Closed-form check on the HNF ellipsoid result for the new weights.
a,b,c=new
v=a*b*168**2/(a+b)
assert v>F(q,4)
assert a+b==1-F(1,108) and c==F(1,108)-F(1,q)
print("If x != y, weighted squared norm >=",v,">",F(q,4))
print("If x == y, z-x is divisible by 108. Take independent Bernoullis")
print("A of mean 108/q and B of mean 1/108; A*((z-x)/108+x*B) is integer,")
print("with mean z/q and variance ((a+b)*x^2+c*z^2)/q.")
```
