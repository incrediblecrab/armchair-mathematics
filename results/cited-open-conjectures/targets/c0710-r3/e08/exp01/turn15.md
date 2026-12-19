```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd,isqrt,prod
import base64,zlib,time
start=time.monotonic()

# Expand the exact pair test in decreasing order of four-set frequency.
# Count a class as settled only after BOTH the Mordell-Weil certificate and
# the exhaustive pair/translation test succeed.
def sq(n):return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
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
    M=p**k;sqrs=bytearray(M)
    for x in range(M//2+1):sqrs[x*x%M]=1
    z=[(x*x%M,pow(x,4,M)) for x in range(M//2+1)]
    return M,sqrs,z,z[::p]
def possible(d,A,B,p,k):
    M,S,Z,V=tab(p,k);a,b,c=d%M,A%M,(B//d)%M
    return any(S[(a*y+b*x+c)%M] for x,y in Z) or any(S[(c*y+b*x+a)%M] for x,y in V)
@lru_cache(None)
def sel(A,B):
    bad=primes(2*B*(A*A-4*B))
    return tuple(d for q in divisors(B) for d in (q,-q)
       if not(d<0 and B//d<0 and (A<=0 or A*A<4*B))
       and all(possible(d,A,B,p,k) for p in bad for k in
               ((2,3,4,5,6,7,9,11) if p==2 else (1,2,3) if p<=13 else (1,2))))
def torbd(u,v):
    g=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if u*v*(v-u)%p==0:continue
        sqrs=Counter(x*x%p for x in range(p))
        g=gcd(g,1+sum(sqrs[x*(x+u)*(x+u-v)%p] for x in range(p)))
        if g==4:break
    return g
def rank1(es):
    for e in es:
        A=3*e-sum(es);B=prod(e-j for j in es if e!=j)
        if len(sel(A,B))*len(sel(-2*A,A*A-4*B))==8:return True
    return False
def dup(X,Z,u,w):return (X*X+u*w*Z*Z)**2,4*X*Z*(X+u*Z)*(X-w*Z)
def dbounds(u,v):
    w=v-u;lo=1
    for p in primes(2*u*v*w):
        mod=1;ls=[0]
        while ls:
            M=mod*p
            ls=[t for x in ls for t in range(x,M,mod)
                if (t*t+u*w)**2%M==0 and 4*t*(t+u)*(t-w)%M==0]
            mod=M
        lo*=mod//p
    return lo,max((1+u*w)**2,4*(1+u)*(1+w))
def DH(z,u,v):
    x,b=z.numerator,z.denominator
    for _ in range(3):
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
    nums=[sg*d*i*i for d in divisors(u*w) for i in range(1,isqrt(h//d)+1) for sg in (-1,1)]
    for b in range(1,isqrt(h)+1):
        bb=b*b
        for a in nums:
            if gcd(a,b)!=1:continue
            n=a*(a+u*bb)*(a-w*bb)
            if n>0 and sq(n):yield F(a,bb),F(isqrt(n),b**3)
def norm(a,b,c,d):
    k=gcd(a,b,c,d)
    return (a//k,b//k,c//k,d//k)
def inv(M):
    a,b,c,d=M
    return (d,-b,-c,a)
def mm(M,N):
    a,b,c,d=M;e,f,g,h=N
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
def roots(a,b,c):
    if a==0:
        assert b or c
        return (None,F(-c,b)) if b else (None,)
    D=b*b-4*a*c
    if not sq(D):return ()
    h=isqrt(D)
    return (F(-b-h,2*a),F(-b+h,2*a))
def realize(J,t):
    if t is None:return 0
    n,b=t.numerator,t.denominator
    if J[0]*b<n<J[-1]*b:return 0
    v=J[0]*b-n or J[-1]*b-n
    return (1 if v>0 else -1) if all(sq(v*(i*b-n)) for i in J) else 0
def progression(J,t,sg):
    a,b=t.numerator,t.denominator
    v=next(sg*(b*i-a) for i in J if b*i!=a)
    if sq(v):v=1
    return -sg*v*a,sg*v*b
def mask(J):return sum(1<<j for j in J)
sh=defaultdict(list);freq=Counter()
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i)
    d=sp(gcd(a,b));uv=a//d**2,b//d**2
    sh[uv].append((i,j,k,d));freq[uv]+=57-k
allkeys=sorted(sh)
def cert(uv):
    u,v=uv;es=(-u,0,v-u)
    if torbd(u,v)!=4:return "torsion",None
    if not rank1(es):return "rank bound",None
    Ps=[(F(j*k,d*d)-u,F(i*j*k,d**3)) for i,j,k,d in sh[uv]]
    P=min(Ps,key=lambda Q:DH(Q[0],u,v));hk=DH(P[0],u,v)
    lo,hi=dbounds(u,v);H=iroot(lo**256*hk**3*hi,768)
    if H>50000:return "saturation box cap",None
    S=list(small(u,v,H))
    G=min([P]+S,key=lambda Q:DH(Q[0],u,v));hg=DH(G[0],u,v)
    if not all(DH(Q[0],u,v)**12>lo**4*hg**3*hi for Q in S):return "height overlap",None
    assert G[1] and G[1]**2==prod(G[0]-e for e in es) and hg**3>lo
    return "certified",(G,lo,hi,hg)
def solve(uv,cert):
    G,lo,hi,hg=cert;u,v=uv;es=(-u,0,v-u);Ms={}
    for i,j,k,d in sh[uv]:
        w=j*k-u*d*d
        for h in range(57-k):
            Ms[h,h+i,h+j,h+k]=norm(w,-h*w-i*j*k,d*d,-h*d*d)
    ls=sorted(Ms);anch=[A for A in ls if A[0]==0]
    pairs=[(A,B) for A in anch for B in ls if A<B]
    assert sum(57-max(A[-1],B[-1]) for A,B in pairs)==len(ls)*(len(ls)-1)//2
    if not pairs:return 0,0,0,[],0,0,None
    C=max(size(mm(Ms[B],inv(Ms[A]))) for A,B in pairs);D=0
    lim=(C**3*lo*hi)**64
    while hg**(3*(D+1))<=lo**(D+1)*lim:D+=1
    T=[None]+[(F(e),F(0)) for e in es];pts={};R=None
    for n in range((D+1)//2+1):
        for P in T:
            Q=add(R,P,es);pts[Q[0] if Q is not None else None]=n
        R=add(R,G,es)
    assert len(pts)==4*((D+1)//2+1)
    bits={A:mask(A) for A in ls}
    un=set();eq=set()
    for A in anch:
        V=inv(Ms[A])
        for z,n in pts.items():
            t=ev(V,z);sg=realize(A,t)
            if not sg:continue
            a,q=progression(A,t,sg)
            m=mask(i for i in range(57) if sq(a+q*i))
            for B in ls:
                if A>=B or bits[B]&m!=bits[B]:continue
                w=ev(Ms[B],t)
                assert w in pts
                if pts[w]!=n:un.add((A,B,t,sg))
    # Work in t directly, so t=infinity is discarded only as q=0 and all
    # finite poles are covered by homogeneous cross multiplication.
    mats={A:[mm(T,Ms[A]) for T in tor(es)] for A in anch}
    for A,B in pairs:
        a,b,c,d=Ms[B]
        for e,f,g,h in mats[A]:
            for t in roots(a*g-e*c,a*h+b*g-e*d-f*c,b*h-f*d):
                sg=realize(A,t)
                if sg and realize(B,t)==sg and realize(tuple(sorted(set(A+B))),t):
                    eq.add((A,B,t,sg))
    assert not eq&un
    sol=sorted(eq|un);best=None
    for A,B,t,sg in sol:
        J=tuple(sorted(set(A+B)));aa,q=progression(J,t,sg)
        for h in range(57-J[-1]):
            a=aa-h*q
            inds=tuple(i for i in range(57) if sq(a+q*i))
            assert all(i+h in inds for i in J)
            rec=(len(inds),a,q,inds,A,B,str(t),h)
            if best is None or rec[0]>best[0]:best=rec
    pos={(A,B) for A,B,_,_ in sol}
    return len(pairs),len(eq),len(un),sol,sum(57-max(A[-1],B[-1]) for A,B in pos),D,best

reasons=Counter();hist=Counter();tot=Counter();settled=set();examples={};top=None;md=0
order=sorted(freq,key=lambda x:(-freq[x],x));last=None
for idx,uv in enumerate(order):
    if time.monotonic()-start>235:break
    why,C=cert(uv);reasons[why]+=1;last=uv
    if not C:continue
    np,ne,nu,sol,nreal,D,best=solve(uv,C)
    n=freq[uv];md=max(md,D)
    tot.update(classes=1,placements=n,all_pairs=n*(n-1)//2,anchored_pairs=np,
               equal_signed_slopes=ne,unequal_signed_slopes=nu,realized_placed_pairs=nreal)
    k=best[0] if best else 0;hist[k]+=1
    if k<=12:settled.add(uv)
    if best and (k not in examples or uv<examples[k][0]):examples[k]=(uv,best)
    if best and (top is None or best[0]>top[1][0]):top=(uv,best)
    if k>=13:print("COUNTEREXAMPLE:",uv,best,flush=True)
    if uv==(12,15):assert (ne,nu,nreal,k)==(2,2,20,11)
    if uv in [(4,6),(66,69)]:assert not sol
    if (idx+1)%1000==0:
        print("Progress:",idx+1,uv,n,dict(tot),round(time.monotonic()-start,1),flush=True)
print("Last model and frequency; #processed of 11563; status:",last,freq[last],sum(reasons.values()),dict(reasons))
print("Exhaustive totals; largest |m²-n²| bound:",dict(tot),md)
print("Histogram of exact model maxima (0=no realizable distinct pair):",dict(sorted(hist.items())))
print("Best realized examples, one per max hit count:",sorted(examples.items()))
print("Global best:",top)
bitmap=bytearray((len(allkeys)+7)//8)
for i,uv in enumerate(allkeys):
    if uv in settled:bitmap[i//8]|=1<<(i%8)
print("Classes certifiably unable to support a 13-hit set; count and sorted-key bitmap:",
      len(settled),base64.b85encode(zlib.compress(bitmap,9)).decode())
print("Seconds:",round(time.monotonic()-start,1))
```
