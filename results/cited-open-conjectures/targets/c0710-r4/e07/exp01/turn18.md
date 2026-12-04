```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from time import monotonic
import numpy as np
from sympy import factorint

# Close the 13 height-bounded gaps from turn 17. A quartet's constant
# point is not required as a generator: a point from any other quartet
# on the same curve, or a separately found rational point, works.
omitted = [
 (0,1,2,15,18),(0,1,3,14,15),(0,1,3,14,17),(0,1,5,15,18),
 (0,1,6,14,17),(0,1,7,13,18),(0,1,10,14,17),(0,2,4,11,15),
 (0,2,9,13,16),(0,2,10,13,17),(0,3,5,13,16),(0,3,7,14,18),(0,5,7,11,18)]
BITS=256
start=monotonic()
def sq(n): return n>=0 and isqrt(n)**2==n
def sqrat(x): return sq(x.numerator) and sq(x.denominator)
def H(x): return max(abs(x.numerator),x.denominator)
def clog(n): return (n-1).bit_length()
def ceil(x): return -((-x.numerator)//x.denominator)
def prim(v):
    g=gcd(*v)
    return tuple(i//g for i in v)
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in factorint(abs(n)).items())
@lru_cache(None)
def ds(n):
    v=[1,-1]
    for p,e in fac(n): v += [p*k for k in v]
    return v
@lru_cache(None)
def local(p,m):
    r=np.arange(m,dtype=np.int64)**2 % m
    s=np.zeros(m,dtype=bool);s[r]=True;v=r[::p]
    return r*r%m,r,v*v%m,v,s
@lru_cache(None)
def img(a,b):
    ps={p for n in (b,a*a-4*b) for p,e in fac(n) if 2<p<=97}
    out=[]
    for D in ds(b):
        if D<0 and b>0 and (a<=0 or a*a<4*b): continue
        for p,m in [(2,256)]+[(p,p*p) for p in sorted(ps)]:
            v4,v2,w4,w2,s=local(p,m);e,f,g=D%m,a%m,(b//D)%m
            if not (s[(e*v4+f*v2+g)%m].any() or s[(e+f*w2+g*w4)%m].any()): break
        else: out.append(D)
    return tuple(out)
@lru_cache(None)
def rankcert(A,B):
    for h in (0,-A,-B):
        r,s=[h-i for i in (0,-A,-B) if h!=i]
        a,b=r+s,r*s;I=img(a,b)
        if len(I)>8: continue
        J=img(-2*a,a*a-4*b)
        if len(I)*len(J)<=8: return a,b,I,J

@lru_cache(None)
def projection(T):
    h=T[0];b,c,d=(v-h for v in T[1:])
    A,B=b*(d-c),c*(d-b)
    s=1
    for p,e in fac(gcd(A,B)): s*=p**(e//2)
    return (A//(s*s),B//(s*s)),prim((b*c*(h+d),b*c,s*s*h,s*s)),(F(b*c,s*s),F(b*c*d,s**3))
def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y=P;u,v=Q
    if x==u and y==-v: return None
    k=(3*x*x+2*(A+B)*x+A*B)/(2*y) if x==u else (v-y)/(u-x)
    z=k*k-(A+B)-x-u
    return z,k*(x-z)-y
@lru_cache(None)
def tors(P,A,B):
    Q=None
    for i in range(8):
        Q=add(P,Q,A,B)
        if Q is None: return True
    return False

@lru_cache(None)
def constants(A,B):
    g=gcd(A,B);a,b=A//g,B//g;G=1
    for p,e in fac(2*a*b*(b-a)):
        vals=[0];m=1
        while vals:
            new=m*p
            vals=[z for c in vals for z in range(c,new,m)
                  if (z*z-a*b)**2%new==0 and 4*z*(z+a)*(z+b)%new==0]
            if vals:m=new
        G*=m
    U=max((1+a*b)**2,4*(1+a)*(1+b))
    V=max(4,(isqrt(2*a*b)+4)//4)*G
    return g,U,V
@lru_cache(None)
def height(P,A,B):
    g,U,V=constants(A,B);Q=P
    for _ in range(4): Q=add(Q,Q,A,B)
    h=H(Q[0]/g)
    return ((F(h.bit_length()-1)-F(clog(V),3))/256,
            (F(clog(h))+F(clog(U),3))/256)

# Enumerate reduced x/g=n/d by residue classes n mod 64; skip nonsquare
# denominators of x before scanning n. This is exhaustive at the cap.
R64={z*z%64 for z in range(64)}
@lru_cache(None)
def residues(gg,A,B,d):
    return tuple(j for j in range(64) if
        (j*gg*(j*gg+A*d)*(j*gg+B*d))%64 in R64)
def points(A,B,cap):
    g=gcd(A,B)
    for d in range(1,cap+1):
        v=gcd(g,d);den=d//v
        if not sq(den): continue
        gg=g//v
        for j in residues(gg%64,A%64,B%64,den%64):
            for n in range(j,cap+1,64):
                u=n*gg
                f=u*(u+A*den)*(u+B*den)
                if sq(f) and gcd(n,d)==1:
                    yield F(u,den),F(isqrt(f),isqrt(den)**3)

seeds=defaultdict(set)
eligible={}
for S in omitted:
    eligible[S]=[]
    for T in combinations(S,4):
        E,M,P=projection(T)
        if rankcert(*E): eligible[S].append((E,T,M))
needed={E for opts in eligible.values() for E,T,M in opts}
for t in combinations(range(1,19),3):
    E,M,P=projection((0,)+t)
    if E in needed and not tors(P,*E): seeds[E].add(P)
for E in sorted(needed):
    for P in points(*E,256):
        if not tors(P,*E): seeds[E].add(P)
for S,opts in eligible.items():
    if any(seeds[E] for E,T,M in opts): continue
    for cap in (2048,8192,32768):
        for E,T,M in opts:
            for P in points(*E,cap):
                if not tors(P,*E):
                    seeds[E].add(P);break
            if seeds[E]: break
        if any(seeds[E] for E,T,M in opts): break
def seedcap(P,E):
    return 1<<ceil(height(P,*E)[1]/4+F(clog(constants(*E)[2]),3))
choices={E:min((seedcap(P,E),P) for P in V) for E,V in seeds.items() if V}
print("Omitted classes with a proven rank-one projection:",
      sum(any(E in choices for E,T,M in opts) for opts in eligible.values()),flush=True)
@lru_cache(None)
def lattice(E):
    A,B=E;cap,seed=choices[E]
    torsion={None};free={seed:height(seed,*E)}
    for P in points(*E,cap):
        if tors(P,*E):
            torsion.update((P,(P[0],-P[1])))
        else:
            free[P]=height(P,*E)
    G=min(free,key=lambda p:free[p][1]);lo,hi=free[G]
    assert lo>0 and min(l for l,h in free.values())>hi/4
    return G,torsion,lo,hi
def recover(S,M,x):
    a,b,c,d=M
    if c*x==a:return None
    t=(b-d*x)/(c*x-a)
    return t if t and H(t)<=1<<BITS and all(1+j*t>0 and sqrat(1+j*t) for j in S) else None

found={};score=Counter();best=None;missing=[]
for S,opts in eligible.items():
    rows=[(choices[E][0],E,T,M) for E,T,M in opts if E in choices]
    if not rows:
        missing.append(S);print("UNRESOLVED: no proven generator seed",S,opts,flush=True);continue
    cap,E,T,M=min(rows);A,B=E;g,U,V=constants(*E)
    G,ts,lo,hi=lattice(E)
    a,b,c,d=M
    a,b,c,d=prim((a,b,g*c,g*d))
    K=max(abs(a)+abs(b),abs(c)+abs(d))
    z=(BITS+clog(K)+F(clog(U),3))/lo
    J=isqrt(z.numerator//z.denominator)
    out=set();P=None
    for j in range(J+1):
        for Z in ts:
            Q=add(P,Z,*E)
            if Q is None:continue
            t=recover(S,M,Q[0])
            if t is not None:out.add(t)
        P=add(P,G,*E)
    found[S]=out
    print("BOUNDED",S,"quartet",T,"E",E,"descent",rankcert(*E),
          "cap",cap,"generator",tuple(map(str,G)),"component torsion",len(ts),
          "height interval",str(lo),str(hi),"index <=",J,"signed slopes",sorted(map(str,out)),flush=True)
    for t in out:
        for k in range(1,56//S[-1]+1):
            n,d=(t/k).as_integer_ratio()
            for h in range(57-k*S[-1]):
                a,q=d*d-h*n*d,n*d
                I=tuple(i for i in range(57) if sq(a+q*i))
                assert all(h+k*i in I for i in S)
                score[len(I)]+=1
                row=(len(I),S,str(t),k,h,a,q,I)
                if best is None or row>best:best=row
print("New bounded classes",len(found),"signed pairs",sum(map(len,found.values())),
      "placements",sorted(score.items()),"best",best,"unresolved",missing)
prior=Counter({5:805,6:1101,7:1522,8:1052,9:959,10:614,11:496,12:159})
prior.update(score)
print("Combined 2^256 height census: classes",963+len(found),"/ 976",
      "signed pairs",80+sum(map(len,found.values())),
      "placement histogram",sorted(prior.items()),"placements",sum(prior.values()))
```
