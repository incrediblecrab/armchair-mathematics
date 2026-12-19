```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd,isqrt,prod
import time
start=time.monotonic()

# Certify the Mordell-Weil data for the next most frequent repeated models.
# No predicted coverage is counted as an exclusion in this step.
priority=[(5,8),(28,30),(55,60),(12,22),(33,40),(10,12),(21,25),
 (7,12),(51,52),(21,24),(88,105),(330,418),(30,42),(264,286),(20,27),
 (300,319),(78,84),(6,10),(275,308),(102,132),(140,162),(42,52),
 (135,143),(53,104),(66,70),(1456,1479),(98,110),(396,682),(162,182),
 (493,528),(18,20),(60,63),(140,143),(247,255),(108,143)]
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
by=defaultdict(set); freq=Counter()
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i)
    d=sp(gcd(a,b));u,v=a//d**2,b//d**2
    by[u,v].add((F(j*k,d*d)-u,F(-i*j*k,d**3)))
    freq[u,v]+=57-k
@lru_cache(None)
def primes(n):
    n=abs(n);p=2;r=[]
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0:n//=p
        p+=1
    return tuple(r+([n] if n>1 else []))
@lru_cache(None)
def divisors(n):
    D=[1]
    for p in primes(n):D += [p*x for x in D]
    return D
@lru_cache(None)
def tab(p,k):
    M=p**k
    sq=bytearray(M)
    for x in range(M//2+1):sq[x*x%M]=1
    v=[(x*x%M,pow(x,4,M)) for x in range(M//2+1)]
    return M,sq,v,v[::p]
def possible(d,A,B,p,k):
    M,sq,z,zp=tab(p,k);a,b,c=d%M,A%M,(B//d)%M
    return any(sq[(a*y+b*x+c)%M] for x,y in z) or any(sq[(c*y+b*x+a)%M] for x,y in zp)
@lru_cache(None)
def sel(A,B):
    cert={};keep=[]
    for d in (sg*d for d in divisors(B) for sg in (-1,1)):
        if d<0 and B//d<0 and (A<=0 or A*A<4*B):
            cert[d]=0;continue
        for p in primes(2*B*(A*A-4*B)):
            ks=(2,3,4,5,6,7,9,11) if p==2 else (1,2,3) if p<=13 else (1,2)
            obstruction=next((k for k in ks if not possible(d,A,B,p,k)),None)
            if obstruction:
                cert[d]=p**obstruction;break
        else:keep.append(d)
    return tuple(sorted(keep)),cert
def rank(u,v):
    es=(-u,0,v-u); best=None
    for e in es:
        A=3*e-sum(es);B=prod(e-j for j in es if e!=j)
        S,C=sel(A,B);D,K=sel(-2*A,A*A-4*B)
        rec=(len(S)*len(D),e,S,D)
        if best is None or rec<best:best=rec
        if best[0]==8:break
    return best
def tbd(u,v):
    orders=[]
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if u*v*(v-u)%p==0:continue
        squares=Counter(x*x%p for x in range(p))
        orders.append((p,1+sum(squares[x*(x+u)*(x-v+u)%p] for x in range(p))))
        g=reduce(gcd,(n for _,n in orders))
        if g==4:break
    return g,orders
def dup(X,Z,u,w):return (X*X+u*w*Z*Z)**2,4*X*Z*(X+u*Z)*(X-w*Z)
def dbounds(u,v):
    w=v-u; lo=1; vals=[]
    for p in primes(2*u*v*w):
        # If p|Z then F0 is a unit. Otherwise enumerate surviving unit-Z
        # residues by lifting only those for which both forms vanish.
        mod=1;ls=[0]
        while ls:
            M=mod*p
            ls=[t for x in ls for t in range(x,M,mod)
                if (t*t+u*w)**2%M==0 and 4*t*(t+u)*(t-w)%M==0]
            mod=M
        lo*=mod//p; vals.append((p,mod//p))
    return lo,max((1+u*w)**2,4*(1+u)*(1+w)),vals
def DH(z,u,v,k=3):
    x,b=z.numerator,z.denominator
    for _ in range(k):
        x,b=dup(x,b,u,v-u);g=gcd(x,b);x//=g;b//=g
    return max(abs(x),abs(b))
def iroot(x,e):
    y=1<<((x.bit_length()+e-1)//e);lo=0
    while y-lo>1:
        h=(lo+y)//2
        if h**e<=x:lo=h
        else:y=h
    return y if y**e<=x else lo
def small(u,v,h):
    w=v-u
    # In lowest terms z=a/b², and every prime occurring oddly in a
    # divides u*w. This enumerates both real components, without a box in y.
    numerators={sg*d*i*i for d in divisors(u*w) for i in range(1,isqrt(h//d)+1)
                for sg in (-1,1)}
    for b in range(1,isqrt(h)+1):
        bb=b*b
        for a in numerators:
            if gcd(a,b)!=1:continue
            n=a*(a+u*bb)*(a-w*bb)
            if n>0 and isqrt(n)**2==n:yield F(a,bb),F(isqrt(n),b**3)
ok=[]; reasons=Counter()
def certify(uv):
    u,v=uv
    tors,orders=tbd(u,v)
    if tors!=4:return f"torsion bound {tors}",None
    rk=rank(u,v)
    if rk[0]!=8:return f"descent product {rk[0]}",None
    # The infinity point has nonzero ordinate, hence is nontorsion.
    P=min(by[uv],key=lambda P:DH(P[0],u,v))
    lo,hi,vals=dbounds(u,v);hk=DH(P[0],u,v);K=64
    H=iroot(lo**(4*K)*hk**3*hi,12*K)
    if H>150000:return f"saturation H={H}",None
    smalls=list(small(u,v,H))
    G=min([P]+smalls,key=lambda Q:DH(Q[0],u,v))
    hg=DH(G[0],u,v)
    # Any proper generator divisor Q of G would have C(Q)<=C(G)/4,
    # C=2*hhat. Such a Q is in the enumerated box for P (or recheck inclusion).
    assert hg<=hk
    # Exclude every nontorsion small point using verified canonical-height intervals.
    if not all(DH(Q[0],u,v)**12>lo**4*hg**3*hi for Q in smalls):
        return "height intervals overlap",None
    G=(G[0],abs(G[1]))
    return "certified",(G,lo,hi,H,len(smalls),rk,orders,vals)
extra=[uv for uv,n in freq.most_common(220) if uv not in priority and uv not in ((4,6),(66,69),(12,15))]
for j,uv in enumerate(priority+extra):
    if time.monotonic()-start>200:break
    why,rec=certify(uv);reasons[why]+=1
    if rec:
        G,lo,hi,H,n,rk,orders,vals=rec
        ok.append((*uv,G[0].numerator,G[0].denominator,G[1].numerator,G[1].denominator,lo,hi))
        if j<len(priority):
            print("Priority certificate: (u,v),G,(lo,hi),divisor H,#small nonbranch z,2-descent:",
                  uv,G,(lo,hi),H,n,rk)
    elif j<len(priority):print("Not certified:",uv,why)
print("Tested, status counts, seconds:",j+1,reasons,round(time.monotonic()-start,1))
# Portable compact records: u,v,xnum,xden,ynum,yden,lo,hi, signed varints.
import base64,zlib
buf=bytearray()
for row in ok:
    for x in row:
        n=2*x if x>=0 else -2*x-1
        while n>=128:buf.append((n&127)|128);n>>=7
        buf.append(n)
print("Complete certified model records, count and base85:",len(ok),
      base64.b85encode(zlib.compress(buf,9)).decode())
```
