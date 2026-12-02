```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from random import Random
from time import monotonic
from sympy import Poly, factorint, primerange, symbols

# Finish the four-pair census as far as certified genus-two disks permit.
# At a fixed prime, different sextets may exclude different slope disks
# of the SAME eight-hit base; their certified exclusions can be combined.
start=monotonic()
def ins(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:
            B[k]=v
            return
        v^=B[k]

@lru_cache(maxsize=200000)
def loc(v,p):
    assert v
    if not p: return int(v<0)
    k=0
    while v%p==0: k,v=k^1,v//p
    if p==2: return k|((((v-1)//2)&1)<<1)|((((v*v-1)//8)&1)<<2)
    return k|(int(pow(v%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v=a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1)^(u*(b>>2))^(v*(a>>2))
    return (u*v*((p-1)//2)^u*(b>>1)^v*(a>>1))&1

@lru_cache(None)
def supp(n): return tuple(map(int,factorint(n)))
@lru_cache(None)
def hpart(n): return prod(int(p)**(int(v)//2) for p,v in factorint(n).items())
def norm(s):
    r=min(s)
    h=hpart(gcd(*(v-r for v in s)))
    return tuple(sorted((v-r)//(h*h) for v in s)),r,h

@lru_cache(None)
def rank(e):
    m=len(e)-1
    dif=[b-a for a,b in combinations(e,2)]
    S=sorted({2}.union(*(supp(d) for d in dif)))
    G,rows=[-1]+S,{}
    for p in [0]+S:
        L=1 if not p else 3 if p==2 else 2
        B={}
        def take(b):
            v=0
            for k in b: v^=k
            assert not v
            ins(B,sum(t<<(j*L) for j,t in enumerate(b[:-1])))
        for r in e:
            a=[r-t for t in e]
            a[a.index(0)]=prod(t for t in a if t)
            take(tuple(loc(t,p) for t in a))
        if p and len(B)<m*L//2:
            levels=set(range(-3,4))
            for d in dif:
                k=0
                while d%p==0: k,d=k+1,d//p
                levels.update(range(max(0,k-2),k+5))
            for k in sorted(levels):
                if len(B)==m*L//2: break
                den,step=p**max(-k,0),p**max(0,k)
                c=loc(den,p)
                for r in e:
                    if len(B)==m*L//2: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a=[den*(r-t)+u*step for t in e]
                        if 0 in a: continue
                        b=[loc(t,p)^c for t in a]
                        f=0
                        for t in b: f^=t
                        if not f: take(b)
                        if len(B)==m*L//2: break
        assert len(B)<=m*L//2
        table=[sum(hil(loc(q,p),v,p)<<j for j,q in enumerate(G)) for v in range(1<<L)]
        for w in B.values():
            b=[(w>>(j*L))%2**L for j in range(m)]
            f=0
            for t in b: f^=t
            ins(rows,sum(table[t^f]<<(j*len(G)) for j,t in enumerate(b)))
    ans=m*len(G)-len(rows)-m
    assert ans>=0
    return ans

def sqrtq(q):
    q=F(q)
    if q<0: return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

X=symbols('X')
def roots(f):
    return {F(int(t.p),int(t.q)) for t in Poly(f,X,domain="QQ").ground_roots()}

@lru_cache(None)
def tors(e):
    f=lambda x:prod(x-r for r in e)
    d=0
    for p in primerange(3,81):
        if len({r%p for r in e})<3: continue
        sq={i*i%p for i in range(1,p)}
        n=1+sum(1 if not f(i)%p else 2*int(f(i)%p in sq) for i in range(p))
        d=gcd(d,n)
        if d==4: return set(map(F,e))
    a,b,c=-sum(e),sum(u*v for u,v in combinations(e,2)),-prod(e)
    N=X**4-2*b*X**2-8*c*X+b*b-4*a*c
    D=4*(X**3+a*X**2+b*X+c)
    layer=set(map(F,e))|{x for x in roots(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b)
                           if sqrtq(f(x)) is not None}
    out=set(layer)
    for _ in range(2):
        halves={x for t in layer for x in roots(N-t*D) if f(x) and sqrtq(f(x)) is not None}
        layer=halves-out
        out|=halves
    return out

@lru_cache(None)
def affine_points(s):
    if len(s)==3:
        e,r,h=norm(s)
        if rank(e): return None
        return tuple(h*h*v+r for v in tors(e))
    z=s[0]
    K=prod(z-u for u in s[1:])
    e,r,h=norm(tuple(-K//(z-u) for u in s[1:]))
    if rank(e): return None
    return (F(z),)+tuple(z+F(K,h*h*v+r) for v in tors(e) if h*h*v+r)

def good_zero(e):
    d=0
    for p in primerange(5,101):
        R={r%p for r in e}
        if len(R)!=5: continue
        sq={w*w%p for w in range(p)}
        if not any(all((x-r)%p in sq for r in R) for x in set(range(p))-R):
            return True
        ch=[0]+[1 if x in sq else -1 for x in range(1,p)]
        w=ch.index(-1)
        n1=p+1+sum(ch[prod(x-r for r in R)%p] for x in range(p))
        n2=p*p+1+sum(ch[prod((a-r)**2-w*b*b for r in R)%p] for a in range(p) for b in range(p))
        d=gcd(d,(n1*n1+n2)//2-p)
        if d in (16,32): return True
    return False

bench=tuple(n for n in range(57) if sqrtq(1+24*n) is not None)
actual=[]
def check(D,B,ts):
    for t in set(ts):
        if not t or any((t+i)/t<=0 or sqrtq((t+i)/t) is None for i in B): continue
        best=(0,None)
        for b in range(57-B[-1]):
            q=1/t
            a=1-b*q
            hits=tuple(n for n in range(57) if sqrtq(a+q*n) is not None)
            h=lcm(a.denominator,q.denominator)
            if len(hits)>best[0]: best=len(hits),(57,int(q*h*h),int(a*h*h),hits)
        actual.append((D,str(t),best))

def canon(s):
    b=s[0]
    g=gcd(*(i-b for i in s))
    I=tuple((i-b)//g for i in s)
    J=tuple(I[-1]-i for i in reversed(I))
    return (J,s[-1],-g) if J<I else (I,b,g)

pool={}
stages=Counter()
for odd in (0,1):
    for D in combinations(range(2-odd,57,2),4):
        B=tuple(sorted((D[-1]+s*d)//2 for d in D for s in (-1,1)))
        if any(B[j+k-1]-B[j]<w for k,w in ((4,4),(5,7),(6,12),(7,15),(8,22))
               for j in range(9-k)): continue
        mask=sum(1<<x for x in B)
        if any(mask&(mask>>g)&(mask>>(2*g))&(mask>>(3*g)) for g in range(1,D[-1]//3+1)): continue
        A=(0,)+tuple(d*d for d in D)
        for s in combinations(A,3):
            xs=affine_points(s)
            if xs is not None: break
        else: xs=None
        if xs is not None:
            check(D,B,((sg*z-D[-1])/2 for x in xs if x>A[-1] and (z:=sqrtq(x)) is not None for sg in (-1,1)))
            stages["projected cubic"]+=1
            continue
        e,_,_=norm(A)
        if rank(e)==0 and good_zero(e):
            stages["projected quintic"]+=1
            continue
        pool[D]=B
print("independent reconstruction before additional sieves",len(pool),stages,flush=True)
assert len(pool)==311

for D,B in list(pool.items()):
    A=(0,)+tuple(d*d for d in D)
    for s in combinations(A,4):
        xs=affine_points(s)
        if xs is not None:
            check(D,B,((sg*z-D[-1])/2 for x in xs if x>A[-1] and (z:=sqrtq(x)) is not None for sg in (-1,1)))
            stages["projected quartic"]+=1
            del pool[D]
            break
    if D not in pool: continue
    for s in combinations(B,4):
        I,b,g=canon(s)
        xs=affine_points(I)
        if xs is None: continue
        check(D,B,(-g*x-b for x in xs))
        stages["four-index elliptic subcover"]+=1
        del pool[D]
        break
print("before new rank-one genus-two disks",len(pool),stages,"seconds",round(monotonic()-start,1),flush=True)

# Exact formal logarithm as in turn 14. Replace the potentially slow
# repeated-addition fallback by a bounded chain; failure only skips a prime.
def direction(e,X,Y,p):
    M=p*p
    def trim(a):
        a=[z%M for z in a]
        while a and not a[-1]: a.pop()
        return a
    def add(a,b,sg=1):
        a=list(a)+[0]*max(0,len(b)-len(a))
        for i,z in enumerate(b): a[i]+=sg*z
        return trim(a)
    def mul(a,b):
        if not a or not b: return []
        c=[0]*(len(a)+len(b)-1)
        for i,z in enumerate(a):
            for j,w in enumerate(b): c[i+j]+=z*w
        return trim(c)
    def div(a,b):
        assert b and b[-1]==1
        a=list(a)
        q=[0]*max(0,len(a)-len(b)+1)
        for i in reversed(range(len(q))):
            z=q[i]=a[i+len(b)-1]
            for j,w in enumerate(b): a[i+j]=(a[i+j]-z*w)%M
        return trim(q),trim(a)
    def rem(a,b): return div(a,b)[1]
    def exact(a,b):
        q,r=div(a,b)
        assert not r
        return q
    def inv(a,u):
        s,t=(rem(a,u)+[0,0])[:2]
        if len(u)==2: return [pow(s,-1,M)] if s%p else None
        c,b,_=u
        n=(s*(s-b*t)+c*t*t)%M
        return trim([(s-b*t)*pow(n,-1,M),-t*pow(n,-1,M)]) if n%p else None
    f=[1]
    for r in e: f=mul(f,[-r,1])
    def reduce(u,v):
        if len(u)<=3: return u,rem(v,u)
        w=exact(add(f,mul(v,v),-1),u)
        if len(w)!=3 or not w[-1]%p: return None
        w=trim([t*pow(w[-1],-1,M) for t in w])
        return w,rem([-t for t in v],w)
    def double(D):
        u,v=D
        iv=inv(mul([2],v),u)
        if iv is None: return None
        k=rem(mul(exact(add(f,mul(v,v),-1),u),iv),u)
        return reduce(mul(u,u),add(v,mul(u,k)))
    def join(D,E):
        u,v=D
        h,w=E
        iv=inv(u,h)
        if iv is None: return None
        k=rem(mul(add(w,v,-1),iv),h)
        return reduce(mul(u,h),add(v,mul(u,k)))
    def ev(a,x):
        z=0
        for w in reversed(a): z=(z*x+w)%M
        return z
    assert ev(f,X)==Y*Y%M
    chi=[0]+[-1]*(p-1)
    for j in range(1,p): chi[j*j%p]=1
    w=chi.index(-1)
    n1=p+1+sum(chi[ev(f,x)%p] for x in range(p))
    n2=p*p+1+sum(chi[prod((a-r)**2-w*b*b for r in e)%p] for a in range(p) for b in range(p))
    n=(n1*n1+n2)//2-p
    jumps={1:([(-X)%M,1],[Y])}
    k=1
    while 2*k<=n:
        v=double(jumps[k])
        if v is None: break
        k*=2
        jumps[k]=v
    for a,b in ((1,4),(1,8),(2,8),(4,16)):
        if a in jumps and b in jumps:
            v=join(jumps[a],jumps[b])
            if v is not None: jumps[a+b]=v
    steps=sorted(jumps,reverse=True)
    pts=[]
    for x in range(p):
        z=ev(f,x)
        for y in range(1,p):
            if (y*y-z)%p==0:
                v=(y+p*((z-y*y)//p)*pow(2*y,-1,p))%M
                pts.append((x,v))
    if len({x for x,y in pts})<2: return None
    rng=Random(p+e[-1])
    for _ in range(16):
        (a,s),(b,t)=rng.sample(pts,2)
        if a==b: continue
        m=(t-s)*pow(b-a,-1,M)%M
        T=mul([-a,1],[-b,1]),trim([s-m*a,m])
        D,j=T,0
        for _ in range(90):
            if j==n: break
            for k in steps:
                if k<=n-j:
                    U=join(D,jumps[k])
                    if U is not None: break
            else: break
            D,j=U,j+k
        if j!=n: continue
        du=add(D[0],T[0],-1)
        assert all(z%p==0 for z in du+add(D[1],T[1],-1))
        la=-(ev(du,a)//p)*pow(2*s*(a-b),-1,p)%p
        lb=-(ev(du,b)//p)*pow(2*t*(b-a),-1,p)%p
        L,H=(la+lb)%p,(a*la+b*lb)%p
        if L or H: return n,(L,H),H*pow(L,-1,p)%p if L else None
        return None
    return None

primes=tuple(primerange(11,60))
squares={p:{x*x%p for x in range(1,p)} for p in primes}
left=set(pool)
inc=defaultdict(list)
disks={}
for D,B in pool.items():
    for s in combinations(B,6):
        I,b,g=canon(s)
        inc[I].append((D,b,g))
    for p in primes:
        disks[D,p]={None}|{t for t in range(p)
            if len({(t+i)%p in squares[p] for i in B if (t+i)%p})<=1}

hist=Counter()
ncert=0
def key(I): return -len({v[0] for v in inc[I]}),I[-1],I
for I in sorted(inc,key=key):
    if monotonic()-start>248 or not left: break
    embeds=[v for v in inc[I] if v[0] in left]
    if not embeds: continue
    K=prod(I[1:])
    e,r,h=norm(tuple(-K//i for i in I[1:]))
    ub=rank(e)
    hist[ub]+=1
    if ub>1: continue
    plans=[]
    for p in primes:
        if K*h%p==0 or len({v%p for v in e})<5: continue
        M=p*p
        x0=-r*pow(h,-2,M)%M
        y0=K*K*pow(h,-5,M)%M
        hits=defaultdict(dict)
        for D,b,g in embeds:
            if not g%p: continue
            for t in disks[D,p]:
                if t is None: x=x0%p
                else:
                    s=(t+b)*pow(g,-1,p)%p
                    if s not in {-i%p for i in I}: continue
                    x=None if not s else (K*pow(s,-1,p)-r)*pow(h,-2,p)%p
                hits[D].setdefault(t,set()).add(x)
        if not hits: continue
        fully=sum(len(v)==len(disks[D,p]) for D,v in hits.items())
        plans.append((-fully,p,x0,y0,hits))
    for _,p,x0,y0,hits in sorted(plans,key=lambda v:v[:2]):
        if not any(D in left for D in hits) or monotonic()-start>252: break
        cert=direction(e,x0,y0,p) if ub else (None,None,"rank zero")
        if cert is None: continue
        n,log,zero=cert
        for D,by_t in hits.items():
            if D not in left: continue
            # Every x in this set represents a rational branch or an original
            # infinity. A nonvanishing annihilator makes both kinds of known
            # residue disks unique, hence impossible for a finite nonbranch hit.
            gone={t for t,v in by_t.items() if any(x!=zero for x in v)}
            disks[D,p]-=gone
            if disks[D,p]: continue
            if ncert<5:
                print("CERT differences",D,"base",pool[D],"last sextet",I,
                      "p",p,"rank <=",ub,"#J",n,"log",log,"differential zero",zero,flush=True)
            ncert+=1
            left.remove(D)
        if not any(D in left for D,_,_ in embeds): break

# Check how many five-pair sets could survive the four-pair obstructions
# alone. Include any realizable bases, not just unresolved ones.
possible=left|{v[0] for v in actual}
five=[d for odd in (0,1) for d in combinations(range(2-odd,57,2),5)
      if all(q in possible for q in combinations(d,4))]
print("rank bounds tested",sorted(hist.items()),"new Chabauty exclusions",ncert,
      "unresolved four-pair bases",len(left),"parity",dict(Counter(d[-1]%2 for d in left)))
print("unresolved difference quadruples",sorted(left))
print("five-pair difference sets surviving the FOUR-pair tests alone",len(five),five[:20])
print("all actual eight-hit slopes from complete lists",actual,
      "wins",[v for v in actual if v[2][0]>len(bench)],"benchmark",bench)
```
