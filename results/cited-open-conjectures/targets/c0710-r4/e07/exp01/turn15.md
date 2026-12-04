```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
import sympy as sp

# Complete the rank-one common-curve test from turn 14. Work on the
# nonnegative real component. Both projections of any admissible five-hit
# solution lie there, and every free-lattice class has a representative
# there, since (-B,0) is rational and on the other component.
cases=[
 ((0,1,2,4,8),(0,1,2,4),(0,2,4,8)),
 ((0,2,3,4,8),(0,2,3,4),(0,2,4,8)),
 ((0,3,4,6,12),(0,3,4,6),(0,4,6,12)),
 ((0,7,9,11,18),(0,7,9,18),(0,9,11,18)),
 ((0,5,6,7,12),(0,5,6,12),(0,6,7,12)),
 ((0,3,8,13,16),(0,3,8,16),(0,8,13,16)),
 ((0,4,7,10,14),(0,4,7,14),(0,7,10,14)),
 ((0,5,7,9,14),(0,5,7,14),(0,7,9,14)),
 ((0,1,6,11,12),(0,1,6,12),(0,6,11,12)),
 ((0,1,3,7,15),(0,1,3,7),(1,3,7,15))]
def square(n):return n>=0 and isqrt(n)**2==n
def root(z):
    z=F(z)
    if square(z.numerator) and square(z.denominator):
        return F(isqrt(z.numerator),isqrt(z.denominator))
    return None
def primitive(M):
    g=gcd(*M)
    return tuple(i//g for i in M)
def adj(M):
    a,b,c,d=M
    return d,-b,-c,a
def comp(M,N):
    a,b,c,d=M;e,f,g,h=N
    return primitive((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
def norm(M):
    a,b,c,d=M
    return max(abs(a)+abs(b),abs(c)+abs(d))
def apply(M,x):
    a,b,c,d=M
    return (a*x+b)/(c*x+d) if c*x+d else None
def proj(T):
    h=T[0];b,c,d=(v-h for v in T[1:])
    A,B=b*(d-c),c*(d-b)
    s=1
    for p,e in sp.factorint(gcd(A,B)).items():s*=int(p)**(e//2)
    return (A//(s*s),B//(s*s)),primitive((b*c*(h+d),b*c,s*s*h,s*s))
def add(P,Q,A,B):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and y==-v:return None
    k=(3*x*x+2*(A+B)*x+A*B)/(2*y) if x==u else (v-y)/(u-x)
    z=k*k-(A+B)-x-u
    return z,k*(x-z)-y
def tors(P,A,B):
    Q=None
    for j in range(1,9):
        Q=add(P,Q,A,B)
        if Q is None:return True
    return False

# z=x/gcd(A,B). Its duplication on coprime homogeneous (n,d) is
# ((n^2-ab*d^2)^2,4*n*d*(n+a*d)*(n+b*d)), a=A/g, b=B/g.
# Bound the gcd EXACTLY, chart by chart, including primes dividing 2.
@lru_cache(None)
def constants(A,B):
    g=gcd(A,B);a,b=A//g,B//g
    gcdmax=1;vals=[]
    for p in map(int,sp.factorint(2*a*b*(b-a))):
        good=[0];m=1
        while good:
            new=m*p
            good=[z for c in good for z in range(c,new,m)
                  if (z*z-a*b)**2%new==0 and 4*z*(z+a)*(z+b)%new==0]
            if good:m=new
        gcdmax*=m;vals.append((p,m))
    # For 0<=z<=1, (z^2-ab)^2>=1. For z>=1 with z^2 outside
    # [ab/2,2ab], the numerator is >=z^4/4. Otherwise the denominator
    # is >=4*z^3>=z^4/4 because sqrt(2ab)<=16 on these models.
    assert a*b>=2 and 2*a*b<=256
    U=max((1+a*b)**2,4*(1+a)*(1+b))
    V=4*gcdmax
    return g,U,V,vals

def clog(n):return (n-1).bit_length()
def ceil(x):return -((-x.numerator)//x.denominator)
def H(z):return max(abs(z.numerator),z.denominator)
def height(P,A,B):
    # alpha=2*canonical height in base 2. Telescope the one-step
    # inequalities H(z)^4/V <= H(2z) <= U*H(z)^4. All endpoints
    # below are rational bounds, not logarithmic floating estimates.
    g,U,V,_=constants(A,B)
    Q=P
    for i in range(4):Q=add(Q,Q,A,B)
    assert Q is not None
    h=H(Q[0]/g)
    return ((F(h.bit_length()-1)-F(clog(V),3))/256,
            (F(clog(h))+F(clog(U),3))/256)

def component(A,B,seed):
    g,U,V,_=constants(A,B)
    assert not tors(seed,A,B)
    _,upper=height(seed,A,B)
    # If seed is not primitive, an identity-component generator has
    # alpha <= alpha(seed)/4. All component torsion also fits this cap.
    cap=1<<ceil(upper/4+F(clog(V),3))
    ts={None};free={seed:height(seed,A,B)}
    for d in range(1,cap+1):
        v=gcd(g,d);den=d//v
        if not square(den):continue
        for n in range(cap+1):
            if gcd(n,d)!=1:continue
            u=n*(g//v)
            f=u*(u+A*den)*(u+B*den)
            if not square(f):continue
            P=F(u,den),F(isqrt(f),isqrt(den)**3)
            if tors(P,A,B):
                ts.update((P,(P[0],-P[1])))
            else:free[P]=height(P,A,B)
    G=min(free,key=lambda p:free[p][1])
    lo,hi=free[G]
    # Were G nonprimitive, its generator would be in the enumerated
    # cap and violate this lower bound, since hi <= upper.
    assert min(l for l,h in free.values())>hi/4 and lo>0
    return G,sorted(ts,key=lambda p:(p is not None,p)),lo,hi,cap

X=sp.Symbol("X")
def equal_absolute_index(R,A,B,ts):
    # |m|=|n| means Q = +/-P+T. Eliminate y from the group law;
    # exceptional x=u can add roots but cannot remove a solution.
    a,b,c,d=R
    N=a*X+b;D=c*X+d
    fx=X*(X+A)*(X+B)
    xs=set()
    for T in ts:
        if T is None:
            pol=N-X*D
        else:
            u,v=map(sp.Rational,T)
            P=D*(fx+v*v)-(X-u)**2*(N+D*(A+B+X+u))
            pol=P**2-4*fx*v*v*D**2
        poly=sp.Poly(pol,X)
        assert not poly.is_zero,("dependent projections",R,T)
        for z in poly.ground_roots():
            xs.add(F(int(z.p),int(z.q)))
    return xs

complete={};scores=Counter();best=None
for S,T,W in cases:
    (A,B),M=proj(T);E,N=proj(W)
    assert E==(A,B)
    R=comp(N,adj(M))
    g,U,V,local=constants(A,B)
    Rz=comp((1,0,0,g),comp(R,(g,0,0,1)))
    K=max(norm(Rz),norm(adj(Rz)))
    seeds=[]
    for mat in (M,N):
        x=F(mat[1],mat[3]); y=root(x*(x+A)*(x+B))
        assert y is not None
        if not tors((x,y),A,B):seeds.append((x,y))
    seed=min(seeds,key=lambda p:height(p,A,B)[1])
    G,ts,lo,hi,cap=component(A,B,seed)
    # |alpha(P)-alpha(Q)| <= log2 K + (log2 U + log2 V)/3.
    # For unequal absolute indices with maximum J, |m^2-n^2|>=2J-1.
    C=F(clog(K))+F(clog(U)+clog(V),3)
    J=int((C/lo+1)/2)
    xs=equal_absolute_index(R,A,B,ts)
    nex=len(xs)
    P=None
    for j in range(J+1):
        for Z in ts:
            Q=add(P,Z,A,B)
            if Q is not None:xs.add(Q[0])
        P=add(P,G,A,B)
    slopes=set()
    for x in xs:
        t=apply(adj(M),x)
        if t is None or t==0:continue
        if all(1+d*t>0 and root(1+d*t) is not None for d in S):slopes.add(t)
    complete[S]=slopes
    print("COMPLETE",S,"E",(A,B),"duplication U,V",U,V,"gcd local maxima",local,
          "generator cap",cap,"G",tuple(map(str,G)),"component torsion order",len(ts),
          "alpha(G) interval",str(lo),str(hi),"K",K,"unequal-index J <=",J,
          "equal-index rational x candidates",nex,"combined x candidates",len(xs),
          "signed nonconstant slopes",sorted(map(str,slopes)),flush=True)
    for t in slopes:
        for dilation in range(1,56//S[-1]+1):
            n,d=(t/dilation).as_integer_ratio()
            for h in range(57-dilation*S[-1]):
                a,q=d*d-h*n*d,n*d
                hits=tuple(i for i in range(57) if square(a+q*i))
                assert all(h+dilation*i in hits for i in S)
                row=(len(hits),S,str(t),dilation,h,a,q,hits)
                scores[len(hits)]+=1
                if best is None or row>best:best=row
print("New complete classes",len(complete),"nonconstant signed-slope placements",sorted(scores.items()),"best",best)
```
