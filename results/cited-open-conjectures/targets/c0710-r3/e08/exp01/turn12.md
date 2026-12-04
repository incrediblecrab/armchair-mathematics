```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod

# Independent whole-class check: no sampling and no removal by reflection or
# dilation. Anchor only by translation. Treat zero realized pairs as a result,
# and require the separately certified 1+8i positive control to be recovered.
models = {
    (4,6): ((F(4),F(-8)), 576,81,4046976162502677121),
    (66,69): ((F(-33),F(198)),20738916,39601,300692150687998718145565398837848951376001),
    (12,15): ((F(6),F(-18)),32400,1369,1427101729)
}
def sq(n): return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def sp(n): return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
def norm(a,b,c,d):
    k=gcd(a,b,c,d)
    return (a//k,b//k,c//k,d//k)
def inv(M):
    a,b,c,d=M
    return d,-b,-c,a
def mm(M,N):
    a,b,c,d=M; e,f,g,h=N
    return norm(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def size(M):
    a,b,c,d=M
    return max(abs(a)+abs(b),abs(c)+abs(d),abs(d)+abs(b),abs(c)+abs(a))
def ev(M,x):
    a,b,c,d=M
    n,k=(1,0) if x is None else (x.numerator,x.denominator)
    u,v=a*n+b*k,c*n+d*k
    return F(u,v) if v else None
def tor(es):
    return [(1,0,0,1)]+[(e,prod(e-i for i in es if e!=i)-e*e,1,-e) for e in es]
def add(P,Q,es):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w:return None
        m=sum(prod(x-e for j,e in enumerate(es) if j!=i) for i in range(3))/(2*y)
    else:m=(w-y)/(z-x)
    h=m*m+sum(es)-x-z
    return h,m*(x-h)-y
def projective_roots(a,b,c):
    if a==0:
        assert b or c, "Unexpected identity"
        return (None,F(-c,b)) if b else (None,)
    D=b*b-4*a*c
    if not sq(D):return ()
    h=isqrt(D)
    return (F(-b-h,2*a),F(-b+h,2*a))
def realize(J,t):
    if t is None:return ()
    w=[i*t.denominator-t.numerator for i in J]
    if min(w)>=0:sg=1
    elif max(w)<=0:sg=-1
    else:return ()
    v=next(x for x in w if x)
    return (sg,) if all(sq(v*x) for x in w) else ()
def progression(A,t,sg):
    a,b=t.numerator,t.denominator
    v=next(sg*(b*i-a) for i in A if b*i!=a)
    return -sg*v*a,sg*v*b
def mask(J):return sum(1<<j for j in J)

by=defaultdict(dict)
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i)
    d2=sp(gcd(a,b))**2; u,v=a//d2,b//d2
    if (u,v) not in models:continue
    w=j*k-u*d2
    for h in range(57-k):
        by[u,v][h,h+i,h+j,h+k]=norm(w,-h*w-i*j*k,d2,-h*d2)

for uv,(G,lo,hi,hk) in models.items():
    u,v=uv;es=(-u,0,v-u);Ms=by[uv];ls=sorted(Ms)
    anchored=[A for A in ls if A[0]==0]
    pairs=[(A,B,mm(Ms[B],inv(Ms[A]))) for A in anchored for B in ls if A<B]
    assert sum(57-max(A[-1],B[-1]) for A,B,_ in pairs)==len(ls)*(len(ls)-1)//2
    C=max(size(M) for _,_,M in pairs)
    D=0
    lim=(C**3*lo*hi)**64
    while hk**(3*(D+1))<=lo**(D+1)*lim:D+=1
    nmax=(D+1)//2
    Ts=[None]+[(F(e),F(0)) for e in es]
    points={};R=None
    for n in range(nmax+1):
        for T in Ts:
            P=add(R,T,es)
            points[P[0] if P is not None else None]=n
        R=add(R,G,es)
    assert len(points)==4*(nmax+1)
    bits={A:mask(A) for A in ls}
    unequal=set();equal=set()
    # Unequal multipliers bound the anchored side. Its four square terms fix
    # the squareclass, so direct square tests find all eligible second sets.
    for A in anchored:
        S=inv(Ms[A])
        for z,n in points.items():
            t=ev(S,z)
            for sg in realize(A,t):
                a,q=progression(A,t,sg)
                m=mask(i for i in range(57) if sq(a+q*i))
                for B in ls:
                    if A>=B or bits[B]&m!=bits[B]:continue
                    w=ev(Ms[B],t)
                    if w not in points or points[w]!=n:
                        assert w in points, "Unequal multipliers exceeded certified bound"
                        unequal.add((A,B,t,sg))
    # Equal multipliers, including poles: solve all four homogeneous degree-
    # two comparisons. Directly testing the entire union also checks the lift.
    TsM=tor(es)
    for A,B,M in pairs:
        a,b,c,d=M;J=tuple(sorted(set(A+B)))
        for e,f,g,h in TsM:
            for z in projective_roots(a*g-e*c,a*h+b*g-e*d-f*c,b*h-f*d):
                t=ev(inv(Ms[A]),z)
                for sg in realize(J,t):
                    equal.add((A,B,t,sg))
    assert not unequal & equal
    rec=unequal|equal
    positives={(A,B) for A,B,t,sg in rec}
    hist=Counter();best=None; best_signed=Counter()
    for A,B,t,sg in sorted(rec):
        J=tuple(sorted(set(A+B)))
        aa,qq=progression(J,t,sg)
        localbest=None
        for h in range(57-J[-1]):
            a=aa-h*qq
            H=tuple(i for i in range(57) if sq(a+qq*i))
            assert all(i+h in H for i in J)
            cand=(len(H),a,qq,H,A,B,str(t),sg,h)
            if localbest is None or cand[0]>localbest[0]:localbest=cand
        hist[localbest[0]]+=1
        best_signed[sg]+=1
        if best is None or localbest[0]>best[0]:best=localbest
    print("model; four-sets; all pairs; translate-anchored pairs; max matrix height,D,nmax:",
          uv,len(ls),len(ls)*(len(ls)-1)//2,len(pairs),C,D,nmax)
    print("Realizable pairs anchored / all placements; unequal/equal signed pair-slopes; max-hit histogram:",
          len(positives),sum(57-max(A[-1],B[-1]) for A,B in positives),
          len(unequal),len(equal),dict(sorted(hist.items())))
    print("Best exact certificate (count,a,q,indices,A,B,t,sign,translation):",best,flush=True)
    if uv==(12,15):
        assert ((0,1,3,6),(1,10,28,55),F(-1,8),1) in rec
    else:
        assert not rec
```
