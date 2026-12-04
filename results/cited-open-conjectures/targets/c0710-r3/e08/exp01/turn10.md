```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce,lru_cache
from collections import Counter,defaultdict
from math import gcd,isqrt,prod
import time

# Exhaust every distinct union from these two certified rank-one models, not
# only the leading unions, and test every embedding in a 57-term progression.
start=time.monotonic()
models={(4,6):((F(4),F(-8)),576,81,4046976162502677121),
        (66,69):((F(-33),F(198)),20738916,39601,300692150687998718145565398837848951376001)}
def sq(n):return n>=0 and isqrt(n)**2==n
def norm(a,b,c,d):
    k=gcd(a,b,c,d)
    if next(x for x in (a,b,c,d) if x)<0:k=-k
    return (a//k,b//k,c//k,d//k)
def mm(M,N):
    a,b,c,d=M;e,f,g,h=N
    return norm(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def inv(M):
    a,b,c,d=M;return norm(d,-b,-c,a)
def ev(M,x):
    a,b,c,d=M
    p,q=(1,0) if x is None else (x.numerator,x.denominator)
    u,v=a*p+b*q,c*p+d*q
    return F(u,v) if v else None
def size(M):
    a,b,c,d=M
    return max(abs(a)+abs(b),abs(c)+abs(d),abs(d)+abs(b),abs(c)+abs(a))
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
@lru_cache(None)
def four(A):
    h=A[0]; i,j,k=(v-h for v in A[1:])
    a,b=k*(j-i),j*(k-i)
    d2=sp(gcd(a,b))**2;u,v=a//d2,b//d2;w=j*k-u*d2
    return (u,v),norm(w,-h*w-i*j*k,d2,-h*d2)
def tor(uv):
    u,v=uv;es=(-u,0,v-u)
    return ((1,0,0,1),)+tuple(norm(e,prod(e-i for i in es if i!=e)-e*e,1,-e) for e in es)
@lru_cache(None)
def choices(A):
    uv,M=four(A);return tuple(mm(T,M) for T in tor(uv))
def add(P,Q,es):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z:
        if y==-w:return None
        m=sum(prod(x-e for j,e in enumerate(es) if j!=i) for i in range(3))/(2*y)
    else:m=(w-y)/(z-x)
    h=m*m+sum(es)-x-z
    return h,m*(x-h)-y
@lru_cache(None)
def multiples(uv,n):
    u,v=uv;es=(-u,0,v-u);G=models[uv][0];R=None;pts={}
    for m in range(n+1):
        for T in [None]+[(F(e),F(0)) for e in es]:
            Z=add(R,T,es);pts[Z[0] if Z else None]=m
        R=add(R,G,es)
    return pts
@lru_cache(None)
def bound(uv,C):
    _,lo,hi,hk=models[uv];d=0
    lim=(C**3*lo*hi)**64
    while hk**(3*(d+1))<=lo**(d+1)*lim:d+=1
    return d
def on(x,uv):
    if x is None:return True
    u,v=uv;p,q=x.numerator,x.denominator
    return sq(q*p*(p+u*q)*(p-(v-u)*q))
def roots(a,b,c):
    if a==0:
        assert b or c
        return (None,F(-c,b)) if b else (None,)
    disc=b*b-4*a*c
    if not sq(disc):return ()
    h=isqrt(disc)
    return (F(-b+h,2*a),F(-b-h,2*a))
@lru_cache(None)
def solveM(uv,M):
    D=bound(uv,size(M));p=multiples(uv,(D+1)//2)
    unequal={x for x,m in p.items() if (w:=ev(M,x)) in p and m!=p[w]}
    equal=set()
    a,b,c,d=M
    for e,f,g,h in tor(uv):
        for z in roots(a*g-e*c,a*h+b*g-e*d-f*c,b*h-f*d):
            if on(z,uv) and on(ev(M,z),uv):equal.add(z)
    return D,tuple(unequal),tuple(equal)
def solve(A,B,uv):
    _,M,V=min((size(M),M,V) for V in choices(A) for W in choices(B) for M in [mm(W,inv(V))])
    D,un,eq=solveM(uv,M)
    return D,{ev(inv(V),z) for z in un},{ev(inv(V),z) for z in eq}
def realize(J,t):
    if t is None:return ()
    w=[i*t.denominator-t.numerator for i in J]
    return tuple(s for s in (-1,1) if min(s*y for y in w)>=0 and
                 all(sq(max(s*z for z in w)*s*y) for y in w))
@lru_cache(None)
def window(r,sg,j0):
    a,b=r.numerator,r.denominator
    scale=sg*(j0*b-a)
    assert scale>0
    aa,qq=-sg*scale*a,sg*scale*b
    H=tuple(i for i in range(57) if sq(aa+qq*i))
    return len(H),aa,qq,H
def best(J,t,sg):
    result=(0,)
    for d in range(1,56//J[-1]+1):
        for h in range(57-d*J[-1]):
            r=h+d*t
            z=window(r,sg,h+(d*J[-1] if sg==1 else 0))
            assert all(h+d*i in z[3] for i in J)
            if z[0]>result[0]:result=z
    return result

by=defaultdict(list)
for i,j,k in combinations(range(1,57),3):
    A=(0,i,j,k);uv=four(A)[0]
    if uv in models:
        by[uv].extend(tuple(h+x for x in A) for h in range(57-k))
allbest=(0,);totals=Counter()
for uv,ls in by.items():
    pairs={}
    for A0,B0 in combinations(ls,2):
        if min(A0[0],B0[0])!=0:continue
        J=tuple(sorted(set(A0+B0)));g=gcd(*J)
        if g!=1:continue  # Dividing all indices by g preserves this model.
        R=tuple(J[-1]-x for x in reversed(J))
        if R<J:continue   # Reflected pairs also occur in ls.
        if J not in pairs:pairs[J]=(A0,B0)
    print("Model, placements, all unordered pairs, primitive union types up to reflection:",
          uv,len(ls),len(ls)*(len(ls)-1)//2,len(pairs),flush=True)
    stats=Counter();bounds=Counter();hist=Counter();controls=[];wins=[]
    for J,(A,B) in pairs.items():
        D,un,eq=solve(A,B,uv);bounds[D]+=1
        stats["unequal finite t"]+=len(un-{None})
        stats["equal finite t"]+=len(eq-{None})
        count=0;loc=(0,)
        for t in (un|eq)-{None}:
            for sg in realize(J,t):
                z=best(J,t,sg);count+=1
                if z[0]>loc[0]:loc=z
                if z[0]>allbest[0]:allbest=z
                if z[0]>=13:wins.append((A,B,t,sg,z))
                if len(controls)<4 or z[0]>min(c[0] for c in controls):
                    controls.append((z[0],A,B,str(t),sg,"unequal" if t in un else "equal",z))
                    controls.sort(key=lambda c:-c[0]);controls=controls[:4]
        stats["realizing signed slopes"]+=count
        stats["unrealizable union types"]+=not count
        hist[loc[0]]+=1
    totals.update(stats)
    print("Exact union solution statistics, D range, max-hit histogram (0=unrealizable):",
          dict(stats),(min(bounds),max(bounds)),dict(sorted(hist.items())))
    print("Best positive controls (hits,A,B,t,sign,case,(hits,a,q,indices)):",controls)
    print("Wins:",wins,flush=True)
assert allbest[0]>0
print("Overall exact maximum for 57-term progressions containing two four-sets in the SAME one of these models:",
      allbest,"combined statistics (sum over models):",dict(totals),"seconds",round(time.monotonic()-start,1))
```
