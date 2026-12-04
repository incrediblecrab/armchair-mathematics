```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from time import monotonic
import numpy as np
from sympy import factorint

# Search the unresolved five-patterns by *slope height*, not by a cutoff
# on the two smallest roots. Certify exhaustion up to H(t)<=2^256 on
# each processed class using a rank-one projection and a proved generator.
start=monotonic()
BITS=256
qbits=int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
qbits|=int("80000000001000000000000000400000000000000000000000000000000000000000000040000000000000000000000000",16)
four=set();j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1:continue
        A,B=b*(d-c),c*(d-b);v=(d-b-c)**2
        if v:
            n=(v*v-16*A*B)**2
            den=16*v*(v+4*A)*(v+4*B)
            if n and 4*n!=v*den:continue
        if qbits>>j&1:four.add((b,c,d))
        j+=1
assert j==499 and len(four)==235
complete={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
 (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
 (0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,7,9,11,18),(0,5,6,7,12),
 (0,3,8,13,16),(0,4,7,10,14),(0,5,7,9,14),(0,1,6,11,12),(0,1,3,7,15)}
def known(T):
    h=T[0];g=gcd(*(i-h for i in T[1:]))
    return tuple((i-h)//g for i in T[1:]) in four
def sq(n):return n>=0 and isqrt(n)**2==n
def sqrat(v):return sq(v.numerator) and sq(v.denominator)
def H(v):return max(abs(v.numerator),v.denominator)
def clog(n):return (n-1).bit_length()
def ceil(v):return -((-v.numerator)//v.denominator)
def primitive(M):
    g=gcd(*M)
    return tuple(i//g for i in M)
@lru_cache(None)
def fac(n):return tuple((int(p),int(e)) for p,e in factorint(abs(n)).items())
@lru_cache(None)
def ds(n):
    v=[1,-1]
    for p,e in fac(n):v += [p*k for k in v]
    return v
@lru_cache(None)
def local(p,m):
    r=np.arange(m,dtype=np.int64)**2%m
    s=np.zeros(m,dtype=bool);s[r]=True;v=r[::p]
    return r*r%m,r,v*v%m,v,s
@lru_cache(None)
def img(a,b):
    ps={p for n in (b,a*a-4*b) for p,e in fac(n) if 2<p<=97}
    out=[]
    for D in ds(b):
        if D<0 and b>0 and (a<=0 or a*a<4*b):continue
        for p,m in [(2,256)]+[(p,p*p) for p in sorted(ps)]:
            u4,u2,v4,v2,s=local(p,m);e,f,g=D%m,a%m,(b//D)%m
            if not (s[(e*u4+f*u2+g)%m].any() or s[(e+f*v2+g*v4)%m].any()):break
        else:out.append(D)
    return tuple(out)
@lru_cache(None)
def rank1(A,B):
    for z in (0,-A,-B):
        r,s=[z-i for i in (0,-A,-B) if z!=i]
        a,b=r+s,r*s
        I=img(a,b)
        if len(I)<=8 and len(I)*len(img(-2*a,a*a-4*b))<=8:return True
    return False

@lru_cache(None)
def proj(T):
    h=T[0];b,c,d=(v-h for v in T[1:])
    A,B=b*(d-c),c*(d-b);s=1
    for p,e in fac(gcd(A,B)):s*=p**(e//2)
    M=primitive((b*c*(h+d),b*c,s*s*h,s*s))
    return (A//(s*s),B//(s*s)),M,(F(b*c,s*s),F(b*c*d,s**3))
def add(P,Q,A,B):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and y==-v:return None
    k=(3*x*x+2*(A+B)*x+A*B)/(2*y) if x==u else (v-y)/(u-x)
    z=k*k-(A+B)-x-u
    return z,k*(x-z)-y
@lru_cache(None)
def tors(P,A,B):
    Q=None
    for i in range(8):
        Q=add(P,Q,A,B)
        if Q is None:return True
    return False
@lru_cache(None)
def model(A,B):
    g=gcd(A,B);a,b=A//g,B//g
    gcdmax=1
    for p,_ in fac(2*a*b*(b-a)):
        vals=[0];m=1
        while vals:
            new=m*p
            vals=[z for c in vals for z in range(c,new,m)
                  if (z*z-a*b)**2%new==0 and 4*z*(z+a)*(z+b)%new==0]
            if vals:m=new
        gcdmax*=m
    # In the middle range ab/2<=z^2<=2ab the denominator >=4z^3.
    # For 0<=z<=1 use (ab-z^2)^2>=1.
    U=max((1+a*b)**2,4*(1+a)*(1+b))
    V=max(4,(isqrt(2*a*b)+4)//4)*gcdmax
    return g,U,V
@lru_cache(None)
def height(P,A,B):
    g,U,V=model(A,B)
    Q=P
    for i in range(3):Q=add(Q,Q,A,B)
    assert Q is not None
    h=H(Q[0]/g)
    return ((F(h.bit_length()-1)-F(clog(V),3))/64,
            (F(clog(h))+F(clog(U),3))/64)
def cap_for(P,A,B):
    return 1<<ceil(height(P,A,B)[1]/4+F(clog(model(A,B)[2]),3))

models=defaultdict(set);rows={}
for r in combinations(range(1,19),4):
    S=(0,)+r
    if gcd(*r)!=1 or S>tuple(S[-1]-v for v in reversed(S)) or S in complete:continue
    TT=list(combinations(S,4))
    if any(known(T) for T in TT):continue
    rows[S]=[]
    for T in TT:
        E,M,P=proj(T)
        if not rank1(*E):continue
        rows[S].append((E,M))
        if not tors(P,*E):models[E].add(P)
assert len(rows)==976
caps={E:min((cap_for(P,*E),P) for P in pts) for E,pts in models.items()}
selected={}
for S,opts in rows.items():
    poss=[(caps[E][0],max(E),E,M) for E,M in opts if E in caps]
    if poss:selected[S]=min(poss)[2:]
print("Unresolved patterns",len(rows),"with a seeded projection",len(selected),
      "selected models",len({E for E,M in selected.values()}),
      "maximum generator-search cap",max(caps[E][0] for E,M in selected.values()),flush=True)

@lru_cache(None)
def lattice(A,B):
    cap,seed=caps[A,B]
    g,U,V=model(A,B)
    ts={None};free={seed:height(seed,A,B)}
    # Denominator of x is a square on this integral monic Weierstrass
    # model. Enumerate reduced x/g of height <=cap, including x=0.
    for d in range(1,cap+1):
        v=gcd(g,d);den=d//v
        if not sq(den):continue
        for n in range(cap+1):
            if gcd(n,d)!=1:continue
            u=n*(g//v);f=u*(u+A*den)*(u+B*den)
            if not sq(f):continue
            P=F(u,den),F(isqrt(f),isqrt(den)**3)
            if tors(P,A,B):ts.update((P,(P[0],-P[1])))
            else:free[P]=height(P,A,B)
    G=min(free,key=lambda p:free[p][1]);lo,hi=free[G]
    assert lo>0 and min(l for l,h in free.values())>hi/4
    return G,tuple(ts),lo
@lru_cache(None)
def xs(A,B,J):
    P=None;G,ts,lo=lattice(A,B);out=set()
    for j in range(J+1):
        for T in ts:
            Z=add(P,T,A,B)
            if Z is not None:out.add(Z[0])
        P=add(P,G,A,B)
    return tuple(out)

found={};status=Counter();hist=Counter();score=Counter();witness=None
for S,(E,M) in sorted(selected.items(),key=lambda z:(caps[z[1][0]][0],z[1][0],z[0])):
    A,B=E;cap=caps[E][0]
    if cap>4096 or monotonic()-start>252:break
    G,ts,lo=lattice(A,B)
    a,b,c,d=M;g,U,V=model(A,B)
    m,n,r,s=primitive((a,b,g*c,g*d))
    # H(x/g)<=||M_z|| H(t). Thus n^2*alpha(G) is bounded
    # without any comparison between two different rank-one lattices.
    K=max(abs(m)+abs(n),abs(r)+abs(s))
    q=(BITS+clog(K)+F(clog(U),3))/lo
    J=isqrt(q.numerator//q.denominator)
    out=set()
    for x in xs(A,B,J):
        if c*x==a:continue
        t=(b-d*x)/(c*x-a)
        if t and H(t)<=1<<BITS and all(1+i*t>0 and sqrat(1+i*t) for i in S):
            out.add(t)
    found[S]=out;status[len(out)]+=1;hist[J]+=1
    for t in out:
        for k in range(1,56//S[-1]+1):
            n,d=(t/k).as_integer_ratio()
            for h in range(57-k*S[-1]):
                a,q=d*d-h*n*d,n*d
                I=tuple(i for i in range(57) if sq(a+q*i))
                assert all(h+k*i in I for i in S)
                score[len(I)]+=1
                row=(len(I),S,str(t),k,h,a,q,I)
                if witness is None or row>witness:witness=row
print("Exact slope-height ceiling",1<<BITS,"processed classes",len(found),
      "not processed",len(rows)-len(found),"signed-list-size histogram",sorted(status.items()))
print("Largest free coefficient needed",max(hist,default=0),
      "nonconstant signed pattern/slope pairs",sum(k*v for k,v in status.items()))
print("All placements of bounded slopes; hit counts",sorted(score.items()),"best",witness)
print("Omitted classes:",sorted(set(rows)-set(found))[:50])
large=sorted(((H(t),S,t) for S,ts in found.items() for t in ts),reverse=True)
print("Highest witnessed slopes by exact height:",[(S,str(t),h) for h,S,t in large[:20]])
for S in [(0,3,4,10,13),(0,1,4,10,14),(0,1,2,11,12),(0,1,6,12,13),
          (0,1,2,5,7),(0,1,5,12,13),(0,1,2,12,13),(0,1,4,11,14),
          (0,1,4,12,13),(0,2,3,7,11)]:
    print("PRIORITY",S,"bounded signed slopes",sorted(map(str,found[S])) if S in found else "not processed")
```
