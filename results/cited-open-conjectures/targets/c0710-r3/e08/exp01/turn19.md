```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, isqrt, prod
import sympy as s
import time

# Independently audit all rational projective identifications for the 13
# residual patterns whose every four-subset has a positive-difference witness.
masks=[23723067730165827,25898034596943881,36879892071057419,40886577905287191,
       41940347057619987,56332395923701929,63051535097270413,65304410833830537,
       77698089242722883,81211303353393209,109353720076083281,117393207465083929,
       117691999654543433]
Js=[tuple(i for i in range(57) if m>>i&1) for m in masks]
assert all(len(J)==13 and J[0]==0 for J in Js) and sum(57-J[-1] for J in Js)==23
start=time.monotonic()
def sq(n):return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
sh=defaultdict(list); models={}
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i);d=sp(gcd(a,b));uv=a//d**2,b//d**2
    sh[uv].append((i,j,k,d));models[i,j,k]=uv,d
def norm(a,b,c,d):
    k=gcd(a,b,c,d)
    if next(x for x in (a,b,c,d) if x)<0:k=-k
    return a//k,b//k,c//k,d//k
def inv(M):
    a,b,c,d=M;return d,-b,-c,a
def mm(M,N):
    a,b,c,d=M;e,f,g,h=N
    return norm(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def ev(M,x):
    a,b,c,d=M;p,q=(1,0) if x is None else (x.numerator,x.denominator)
    u,v=a*p+b*q,c*p+d*q
    return F(u,v) if v else None
def triple(p,q,r):
    return norm(q-r,-p*(q-r),q-p,-r*(q-p))
@lru_cache(None)
def cr(A):
    p,q,r,x=A;z=ev(triple(p,q,r),x)
    return min(z,1/z,1-z,1/(1-z),z/(z-1),(z-1)/z)
@lru_cache(None)
def four(A):
    h=A[0];i,j,k=(v-h for v in A[1:]);uv,d=models[i,j,k]
    w=j*k-uv[0]*d*d
    return uv,norm(w,-h*w-i*j*k,d*d,-h*d*d)
@lru_cache(None)
def lifts(A,B):
    V=triple(*B[:3]);out=[]
    for p,q,r,x in permutations(A):
        M=mm(inv(triple(p,q,r)),V)
        if ev(M,B[3])!=x:continue
        a,b,c,d=M
        v=prod(a-c*i for i in A)
        if sq(v) and v:
            # F_A(M(t))*(ct+d)^4 = v*F_B(t); roots and leading
            # coefficient suffice, but check a nonbranch argument too.
            assert prod((b-a)-i*(d-c) for i in A)==v*prod(-1-i for i in B)
            out.append(M)
    return tuple(out)
patterns=[];audit=Counter()
for J in Js:
    buckets=defaultdict(list);rep=defaultdict(list)
    for A in combinations(J,4):buckets[cr(A)].append(A)
    for ls in buckets.values():
        for A,B in combinations(ls,2):
            V=lifts(A,B);u=four(A)[0]
            assert bool(V)==(u==four(B)[0])
            audit['cross-ratio pair occurrences']+=1
            if V:
                rep[u].append((A,B))
                audit['square-lifting pair occurrences']+=1
                audit['square-lifting maps']+=len(V)
    patterns.append(rep)
print("Independent permutation/square-twist audit:",dict(audit),
      "distinct repeated models",len(set.union(*(set(R) for R in patterns))),flush=True)

# Exact Kummer lower bounds. The two components for E are (x,x-u);
# at a root replace the zero component by the derivative at that root.
@lru_cache(None)
def fac(n):return tuple((int(p),int(a)) for p,a in s.factorint(abs(n)).items())
@lru_cache(None)
def divis(n):
    D=[1]
    for p,_ in fac(n):D += [p*x for x in D]
    return D
pid={-1:0}
@lru_cache(None)
def bits(n):
    assert n
    v=int(n<0)
    for p,a in fac(n):
        if a%2:v|=1<<pid.setdefault(p,len(pid))
    return v
def put(bas,k):
    while k:
        i=k.bit_length()-1
        if i not in bas:bas[i]=k;return True
        k^=bas[i]
    return False
def pairbits(x,y):
    n=0
    for j,k in enumerate((bits(x),bits(y))):
        while k:
            b=k&-k;k-=b;n|=1<<(2*(b.bit_length()-1)+j)
    return n
def direct(uv):
    u,v=uv;es=(0,u,v);bas={};W=[];pts=set()
    def include(a,b):
        if (a,b) in pts:return
        pts.add((a,b))
        n=a*(a-u*b*b)*(a-v*b*b)
        assert sq(n)
        k=pairbits(*(a-e*b*b or prod(e-h for h in es if e!=h) for e in es[:2]))
        if put(bas,k):W.append((a,b,isqrt(n)))
    for e in es:include(e,1)
    for i,j,k,d in sh[uv]:include(j*k,d)
    if len(bas)<4:
        for b in (1,2,3,4):
            for a in range(min(v*b*b+1000,25000)+1):
                if gcd(a,b)==1 and sq(a*(a-u*b*b)*(a-v*b*b)):
                    include(a,b)
                    if len(bas)>=4:return W,pts
    return W,pts

@lru_cache(None)
def table(p,k):
    M=p**k
    S=bytearray(M)
    for x in range(M//2+1):S[x*x%M]=1
    Z=[(x*x%M,pow(x,4,M)) for x in range(M//2+1)]
    return M,S,Z,Z[::p]
def local(d,A,B,p,k):
    M,S,Z,V=table(p,k);a,b,c=d%M,A%M,(B//d)%M
    return any(S[(a*y+b*x+c)%M] for x,y in Z) or any(S[(c*y+b*x+a)%M] for x,y in V)
@lru_cache(None)
def sel(A,B):
    return [d for dd in divis(B) for d in (dd,-dd)
        if not (d<0 and B//d<0 and (A<=0 or A*A<4*B))
        and all(local(d,A,B,p,k) for p,_ in fac(2*B*(A*A-4*B)) for k in
                ((2,3,4,5,6,7,9,11) if p==2 else (1,2,3) if p<=13 else (1,2)))]
def ku_bound(A,B,ds,known,N,M):
    bas={};W=[]
    def include(k,rec):
        if put(bas,bits(k)):W.append(rec)
    include(B,("branch",B))
    for a,b in known:
        if a:include(a,("point",a,b))
    for d in ds:
        if not put(dict(bas),bits(d)):continue
        c=B//d
        for n in range(1,N+1):
            # x=d*(m/n)^2. Every accepted class has a rational witness,
            # even if this bounded search doesn't fill the Selmer group.
            n2=n*n;b0=A*n2;c0=c*n2*n2
            # Pre-sieve exact congruences, using the period of m modulo 504.
            ysq=qr504
            allowed=[r for r in range(504) if (d*r**4+b0*r*r+c0)%504 in ysq]
            found=False
            for r in allowed:
                for m in range(r or 504,M+1,504):
                    if gcd(m,n)!=1:continue
                    m2=m*m;h=(d*m2+b0)*m2+c0
                    if sq(h):
                        include(d,("quartic",d,m,n,isqrt(h)));found=True;break
                if found:break
            if found:break
    return len(bas),W
qr504={i*i%504 for i in range(504)}
status={};proof={};ones={}
for uv in sorted(set.union(*(set(R) for R in patterns))):
    u,v=uv;W,pts=direct(uv)
    if len(W)>=4:
        status[uv]="rank>=2";proof[uv]=("Kummer",W[:4]);continue
    opt=[]
    for e in (0,u,v):
        A=3*e-u-v;B=prod(e-j for j in (0,u,v) if j!=e)
        S=sel(A,B);D=sel(-2*A,A*A-4*B)
        opt.append((len(S)*len(D),e,A,B,S,D))
    upper=min(x[0] for x in opt)
    if upper<=4:
        status[uv]="rank=0";continue
    if upper==8:
        status[uv]="rank<=1";ones[uv]=pts;continue
    for N,M in ((8,100),(32,700),(96,3000)):
        for _,e,A,B,S,D in opt:
            r,V=ku_bound(A,B,S,[(a-e*b*b,b) for a,b in pts],N,M)
            q,U=ku_bound(-2*A,A*A-4*B,D,[],N,M)
            if r+q>=4:
                status[uv]="rank>=2";proof[uv]=("2-isogeny",e,A,B,V,U);break
        if uv in status:break
    else:status[uv]="unclassified"
print("All repeated model statuses:",Counter(status.values()))
print("Non-high-rank or still unclassified models:",[(uv,z) for uv,z in status.items() if z!="rank>=2"])
print("Extra lower certificates from the dual isogeny:",[(uv,z) for uv,z in proof.items() if z[0]=="2-isogeny"],flush=True)

# If a rank-one upper bound remains, do not discard it merely because earlier
# canonical-height intervals overlapped. A finite LIST containing a generator
# suffices: for each possible generator enumerate the bounded multiplier cases.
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
def coord(P):return P[0] if P is not None else None
def heights(u,v):
    w=v-u;lo=1
    for p,_ in fac(2*u*v*w):
        mod=1;L=[0]
        while L:
            M=mod*p
            L=[t for x in L for t in range(x,M,mod)
               if (t*t+u*w)**2%M==0 and 4*t*(t+u)*(t-w)%M==0]
            mod=M
        lo*=mod//p
    return lo,max((1+u*w)**2,4*(1+u)*(1+w))
def dh(z,u,w,k):
    a,b=z.numerator,z.denominator
    for _ in range(k):
        a,b=(a*a+u*w*b*b)**2,4*a*b*(a+u*b)*(a-w*b)
        g=gcd(a,b);a//=g;b//=g
    return max(abs(a),abs(b))
def small(u,w,H,ds):
    for d in divis(u*w):
        for m in range(1,isqrt(H//d)+1):
            for a in (d*m*m,-d*m*m):
                for b in ds:
                    if b*b>H or gcd(a,b)!=1:continue
                    n=a*(a+u*b*b)*(a-w*b*b)
                    if n>0 and sq(n):yield F(a,b*b),F(isqrt(n),b**3)
MW={}
for uv,pts in ones.items():
    u,v=uv;w=v-u;es=(-u,0,w);lo,hi=heights(u,v)
    tors={None,*[(F(e),F(0)) for e in es]}
    for P in small(u,w,int(s.integer_nthroot(lo,3)[0]),[1]):
        Q=P
        for n in range(2,9):
            Q=add(Q,P,es)
            if Q is None:
                tors.update((P,(P[0],-P[1])));break
    Ps=[(F(a,b*b)-u,F(isqrt(a*(a-u*b*b)*(a-v*b*b)),b**3)) for a,b in pts]
    Ps=[P for P in Ps if P not in tors]
    if not Ps:continue
    P=min(Ps,key=lambda Z:dh(Z[0],u,w,4))
    hp=dh(P[0],u,w,4);K=256
    H=int(s.integer_nthroot(lo**(4*K)*hp**3*hi,12*K)[0]);ds=set()
    for T in tors:
        x=coord(add(P,T,es));b=isqrt(x.denominator)
        assert b*b==x.denominator
        ds.update(map(int,s.divisors(b)))
    G={P}
    for Q in small(u,w,H,ds):
        if Q not in tors and dh(Q[0],u,w,4)**12<=lo**4*hp**3*hi:G.add(Q)
    MW[uv]=(tors,G,lo,hi)
    print("Proper-divisor search (model, torsion, H, denominators, possible generator list):",
          uv,len(tors),H,sorted(ds),sorted(G))
X=s.symbols('X')
def compare(uv,A,B):
    u,v=uv;w=v-u;es=(-u,0,w);T,G,lo,hi=MW[uv]
    V=four(A)[1];a,b,c,d=mm(four(B)[1],inv(V))
    C=max(abs(a)+abs(b),abs(c)+abs(d),abs(d)+abs(b),abs(c)+abs(a))
    out=set();mx=0
    for P in G:
        k=4;hg=dh(P[0],u,w,k)
        while hg**3<=lo:
            k+=1;hg=dh(P[0],u,w,k)
        D=0
        while hg**(3*(D+1))<=lo**(D+1)*(C**3*lo*hi)**(4**k):D+=1
        mx=max(mx,D);Q=None;pts=set()
        for n in range((D+1)//2+1):
            pts.update(coord(add(Q,U,es)) for U in T);Q=add(Q,P,es)
        out.update(x for x in pts if ev((a,b,c,d),x) in pts)
    for U in T:
        if U is None or U[1]==0:
            if U is None:e,f,g,h=1,0,0,1
            else:
                e=int(U[0]);f=prod(e-j for j in es if e!=j)-e*e;g,h=1,-e
            P=s.Poly((a*X+b)*(g*X+h)-(e*X+f)*(c*X+d),X)
            assert not P.is_zero
            if P.degree()<2:out.add(None)
        elif U[1]>0:
            e,k=map(int,U);A2=u-w;A4=-u*w
            br=(c*X+d)*(e*X**2+(A4+2*A2*e+e*e)*X+A4*e)-(a*X+b)*(X-e)**2
            P=s.Poly(br**2-4*k*k*X*(X+u)*(X-w)*(c*X+d)**2,X)
            assert not P.is_zero
            out.update((F(e),None))
            if c:out.add(F(-d,c))
        else:continue
        out.update(F(int(r.p),int(r.q)) for r in P.ground_roots())
    return {ev(inv(V),x) for x in out}-{None},mx
tally=Counter();wts=Counter();wins=[]
for mask,J,R in zip(masks,Js,patterns):
    avail=sorted(R.keys()&MW.keys())
    if avail:
        uv=avail[0];A,B=R[uv][0];ts,D=compare(uv,A,B)
        for t in ts:
            p,b=t.numerator,t.denominator
            z=next(i*b-p for i in J if i*b!=p)
            if all(sq(z*(i*b-p)) for i in J):
                hits=[i for i in range(57) if sq(z*(i*b-p))]
                wins.append((mask,uv,-p*z,b*z,hits))
        label="additional rank-one test"
        print("Additional exact rank-one test (mask, model, pair, D, candidate t):",
              mask,uv,(A,B),D,sorted(map(str,ts)))
    elif all(status[uv] in ("rank=0","rank>=2") for uv in R):
        label="provably no rank-one pair"
    else:label="rank unresolved"
    tally[label]+=1;wts[label]+=57-J[-1]
    print("Pattern:",mask,len(R),sum(map(len,R.values())),label,
          [uv for uv in R if status[uv] not in ("rank=0","rank>=2")])
print("Final all-four-witnessed residual audit (anchored and placed):",tally,wts)
print("13-hit certificates:",wins)
J=(0,1,3,11,22,25,32,36,41,42,48,49,55)
R=patterns[Js.index(J)]
for uv,ls in sorted(R.items()):
    print("Blind-spot certificate: model, pairs, rank proof:",uv,ls,proof[uv])
print("Benchmark square roots:",[isqrt(1+24*i) for i in range(57) if sq(1+24*i)],
      "seconds",round(time.monotonic()-start,1))
```
