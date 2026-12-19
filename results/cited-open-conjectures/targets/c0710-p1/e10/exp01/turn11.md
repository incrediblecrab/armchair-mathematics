```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod
from sympy import factorint, primerange

# Target only the unresolved induced quintet and its one remaining
# 13-index lift. Seek a finite-list certificate at the SAME x using
# two quartet product points on one rank-one elliptic curve. Their
# abscissae are explicit fractional linear functions of x, so their
# logarithmic heights differ by a bounded amount. On a rank-one curve
# the canonical heights are integer squares times one fixed height.
panels = [
    ("induced", (0,1,49,51,65)),
    ("remaining lift x=z-37",
     (0,1,4,12,19,29,33,38,39,46,52,53,55)),
]

@lru_cache(None)
def fac(n):
    assert n
    return tuple((int(p),int(e)) for p,e in factorint(abs(n)).items())

def chart_of(J):
    a,b,c,d=J
    i,j,k=b-a,c-a,d-a
    K=i*j*k
    R=sorted((-j*k,-i*k,-i*j))
    g=prod(p**(e//2) for p,e in fac(gcd(R[1]-R[0],R[2]-R[0])))
    # Standardize by translating the middle root to 0; do not identify
    # a curve with its negative quadratic twist.
    roots=tuple((v-R[1])//g**2 for v in R)
    off=F(-R[1],g*g)
    scale=F(K,g*g)
    Yinf=F(K,g**3)
    assert Yinf**2==prod(off-v for v in roots)
    return roots,(a,off,scale,Yinf)

@lru_cache(None)
def local_chart(p):
    M=256 if p==2 else p**(3 if p<=7 else 2)
    R={x*x%M for x in range(M)}
    V={x*x%M for x in range(0,M,p)}
    return M,R,[(x,x*x%M) for x in R],[(x,x*x%M) for x in V]

@lru_cache(120000)
def loc(p,e,c,f):
    M,R,X,Y=local_chart(p)
    return (e in R or f in R or
            any((e*x2+c*x+f)%M in R for x,x2 in X) or
            any((e+c*x+f*x2)%M in R for x,x2 in Y))

@lru_cache(None)
def image(c,b):
    D=c*c-4*b
    places=[(p,local_chart(p)[0]) for p in sorted(
        {2}|{p for v in (b,D) for p,k in fac(v) if p<=101})]
    ds=[1]
    for p,k in fac(b):
        ds += [p*v for v in ds]
    out=[]
    for v in ds:
        for e in (v,-v):
            f=b//e
            if e<0 and f<0 and (c<=0 or D<0):
                continue
            if all(loc(p,e%M,c%M,f%M) for p,M in places):
                out.append(e)
    return tuple(sorted(out))

@lru_cache(None)
def descent(R):
    certs=[]
    for r in R:
        s,t=(r-v for v in R if v!=r)
        c,b=s+t,s*t
        K,L=image(c,b),image(-2*c,c*c-4*b)
        upper=(len(K)*len(L)).bit_length()-1-2
        certs.append((upper,c,b,K,L))
    return min(certs)

def add(P,Q,R):
    if P is None or Q is None:
        return Q if P is None else P
    c=-sum(R)
    b=R[0]*R[2]
    x,y=P
    u,v=Q
    if x==u and y==-v:
        return None
    s=(3*x*x+2*c*x+b)/(2*y) if x==u else (v-y)/(u-x)
    w=s*s-c-x-u
    return w,s*(x-w)-y

def mul(k,P,R):
    out=None
    while k:
        if k&1:
            out=add(out,P,R)
        k//=2
        if k:
            P=add(P,P,R)
    return out

@lru_cache(None)
def tors_bound(R):
    n=0
    reductions=[]
    D=prod(u-v for u,v in combinations(R,2))
    for p in map(int,primerange(3,104)):
        if D%p:
            order=1+sum(sum(1 for y in range(p) if y*y%p==v)
                        for v in (prod(x-w for w in R)%p for x in range(p)))
            g=gcd(n,order)
            if g!=n:
                n=g
                reductions.append((p,order))
            if n==4:
                break
    return n,tuple(reductions)

def matrix(C):
    a,o,k,_=C
    return (o,o*a+k,F(1),F(a))

def relative(C,D):
    a,b,c,d=matrix(C)
    e,f,g,h=matrix(D)
    H=(e*d-f*c,f*a-e*b,g*d-h*c,h*a-g*b)
    den=__import__("math").lcm(*(v.denominator for v in H))
    H=tuple(int(den*v) for v in H)
    div=gcd(*H)
    H=tuple(v//div for v in H)
    # h(M(P))-h(P) <= log of maximum absolute row sum.
    A,B,C,D=H
    bound=max(abs(A)+abs(B),abs(C)+abs(D),abs(D)+abs(B),abs(C)+abs(A))
    return bound,H

for label,S in panels:
    groups=defaultdict(list)
    for J in combinations(S,4):
        R,C=chart_of(J)
        groups[R].append((J,C))
    repeated={R:v for R,v in groups.items() if len(v)>1}
    hist=Counter()
    ranked=[]
    for R,V in repeated.items():
        cert=descent(R)
        hist[cert[0]]+=1
        if cert[0]!=1:
            continue
        n,red=tors_bound(R)
        pts={(C[1],C[3]) for J,C in V}
        # Certify rank exactly 1 by showing the torsion-order bound
        # does not annihilate an exhibited point, using exact additions.
        non=[P for P in pts if mul(n,P,R) is not None]
        if not non:
            continue
        pair=min((relative(C,D),J,K,C,D)
                 for (J,C),(K,D) in combinations(V,2))
        (B,H),J,K,C,D=pair
        w=min(non,key=lambda P:max(abs(P[0].numerator),P[0].denominator))
        ranked.append((max(abs(v) for v in R), B, R,J,K,C,D,H,cert,n,red,w,len(V)))
    print(label,"quartets",sum(map(len,groups.values())),
          "repeated rationally isomorphic quotient curves",len(repeated),
          "rank-upper histogram",dict(hist),
          "certified rank-one options",len(ranked),flush=True)
    for row in sorted(ranked)[:8]:
        size,B,R,J,K,C,D,H,cert,n,red,w,num=row
        print(" roots",R,"copies",num,"quartets",J,K,
              "abscissa charts (anchor,offset,scale,y_infty)",C,D,
              "relative matrix",H,"height-difference norm",B,
              "descent",cert,"torsion bound",n,red,"nontorsion point",w,flush=True)
```
