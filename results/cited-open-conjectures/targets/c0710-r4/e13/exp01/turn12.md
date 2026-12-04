```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from time import monotonic

start=monotonic()
def shape(v):
    w=tuple(x-v[0] for x in v); g=gcd(*w)
    w=tuple(x//g for x in w)
    return min(w,tuple(w[-1]-x for x in w[::-1]))

B={i for i in range(57) if isqrt(1+24*i)**2==1+24*i}
edits=[((5,12),(33,44,54)),((26,51),(38,53,54)),((12,51),(38,53,54)),
       ((2,7),(13,29,56)),((12,),(33,56)),((1,12),(33,34,56)),
       ((12,40),(33,44,56)),((5,12),(33,44,56)),((1,12),(33,44,56)),
       ((2,7),(29,49,56)),((51,),(53,56)),((26,51),(49,53,56)),
       ((22,51),(49,53,56)),((12,),(53,56)),((0,7),(34,53,56)),
       ((5,12),(44,54,56))]
models=[tuple(sorted(B.difference(o).union(a))) for o,a in edits]+[
       (0,1,2,4,7,20,29,30,33,41,42,51,56),
       (0,2,10,13,24,25,27,31,32,38,44,53,54),
       (0,1,2,7,26,29,33,35,40,44,48,51,56),
       (0,1,10,11,17,18,24,30,44,49,51,53,56),
       (0,3,9,10,17,22,26,31,37,50,51,53,55)]
cover=defaultdict(set)
for j,v in enumerate(models):
    for w in combinations(v,6):cover[shape(w)].add(j)

@lru_cache(maxsize=90000)
def factors(n):
    f=[];d=2
    while d*d<=n:
        if n%d==0:
            f.append(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:f.append(n)
    return tuple(f)

def insert(basis,v):
    while v:
        j=v.bit_length()-1
        if j not in basis:basis[j]=v;return
        v^=basis[j]

@lru_cache(maxsize=220000)
def loc(p,x):
    assert x
    v=0
    while x%p==0:x//=p;v^=1
    return v+2*((x%8)//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1))

@lru_cache(None)
def hil(p,a,b):
    if p==2:return (((a>>1)&(b>>1))^(a&(b>>1))^(a&(b>>2))^
                     (b&(a>>1))^(b&(a>>2)))&1
    return ((a&b&((p-1)//2))^(a&(b>>1))^(b&(a>>1)))&1

def rankbound(s):
    choices=[]
    for a in s:
        v=[a-j for j in s if j!=a];L=prod(v)
        roots=sorted(-L//x for x in v)
        g=gcd(*(x-roots[0] for x in roots));h=1
        for p in factors(g):
            while g%(p*p)==0:g//=p*p;h*=p
        e=tuple((x-roots[0])//(h*h) for x in roots)
        choices.append((e[-1],e))
    _,e=min(choices)
    primes=sorted({2}.union(*(factors(y-x) for x,y in combinations(e,2))))
    gens=(-1,*primes);n=len(gens)
    rows={}
    for j in range(n):insert(rows,sum(1<<(j+i*n) for i in range(5)))
    for w in range(1,32):
        if not ((w&30).bit_count()%2 or (w&24).bit_count()%2):
            insert(rows,sum(1<<(i*n) for i in range(5) if w>>i&1))
    ranks=[len(rows)]
    for j,p in enumerate(primes,1):
        k=3 if p==2 else 2;want=6 if p==2 else 4;basis={}
        def sample(h,den=1):
            t=[h-den*r for r in e]
            if 0 in t:
                z=t.index(0);t[z]=prod(t[:z]+t[z+1:])
            a,b,c,d,f=(loc(p,y) for y in t)
            if not a^b^c^d^f:insert(basis,a|(b<<k)|(c<<(2*k))|(d<<(3*k))|(f<<(4*k)))
        for r in e:sample(r)
        if p==2:
            for u in range(1,16,2):sample(u,4)
        scale=1
        while len(basis)<want and scale<=8*p*p*e[-1]:
            for r in e:
                for u in (range(1,8,2) if p==2 else range(1,p)):sample(r+scale*u)
                if len(basis)==want:break
            scale*=p
        assert len(basis)<=want
        v=[loc(p,g) for g in gens]
        R=[sum(hil(p,u,z)<<j for j,z in enumerate(v)) for u in range(1<<k)]
        for w in basis.values():
            insert(rows,sum(R[(w>>(k*i))%(1<<k)]<<(n*i) for i in range(5)))
        for i in range(5):
            if all((e[i]-e[h])%p for h in range(5) if h!=i):
                insert(rows,1<<(n*i+j))
        ranks.append(len(rows))
    return 5*n-len(rows)-4,(e,tuple(primes),tuple(ranks))

def allowed(s,p):
    qr={i*i%p for i in range(1,p)}
    return [z for z in range(p) if len({(z-i)%p in qr for i in s if (z-i)%p})<=1]

# Kummer direction test using only arithmetic mod p^2. In the monic model
# X=L/z, L=prod(-s_i : i>0), the infinities become P=(0,+/-L^2).
# Compute two multiples of D=[P-infty] in the same smooth Mumford chart.
# For their difference log/p, the X dX/(2Y) coordinate is minus the
# X-coefficient of X*(delta u/p)/(2v) mod u. Nonzero implies that the
# annihilating differential is nonzero at BOTH original infinities.
class BadChart(Exception):pass
def direction(s,p,limit=105):
    M=p*p
    def trim(v):
        v=[x%M for x in v]
        while v and not v[-1]:v.pop()
        return tuple(v)
    def sub(v,w):
        return trim((v[i] if i<len(v) else 0)-(w[i] if i<len(w) else 0)
                    for i in range(max(len(v),len(w))))
    def mul(a,b):
        if not a or not b:return ()
        t=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):t[i+j]+=x*y
        return trim(t)
    def scale(a,c):return trim(c*x for x in a)
    def div(a,b):
        if not b or b[-1]%p==0:raise BadChart
        iv=pow(b[-1],-1,M); q=[0]*max(0,len(a)-len(b)+1)
        a=list(a)
        while len(a)>=len(b):
            d=len(a)-len(b);z=a[-1]*iv%M;q[d]=z
            for j,v in enumerate(b):a[d+j]=(a[d+j]-z*v)%M
            while a and not a[-1]:a.pop()
        return trim(q),tuple(a)
    def rem(a,b):return div(a,b)[1]
    def inverse(a,u):
        # Linear solve in the fixed monic quotient of degree one or two.
        a=rem(a,u);a0=a[0] if a else 0
        if len(u)==2:
            if a0%p==0:raise BadChart
            return (pow(a0,-1,M),)
        assert len(u)==3
        a1=a[1] if len(a)>1 else 0
        v0=a0-a1*u[1];det=a0*v0+a1*a1*u[0]
        if det%p==0:raise BadChart
        return scale((v0,-a1),pow(det,-1,M))
    def reduce(u,v):
        v=rem(v,u)
        while len(u)>3:
            h,r=div(sub(f,mul(v,v)),u)
            assert not r
            if not h or h[-1]%p==0:raise BadChart
            u=scale(h,pow(h[-1],-1,M));v=rem(scale(v,-1),u)
        assert not rem(sub(f,mul(v,v)),u)
        return u,v
    def add(A,B,dbl):
        u,v=A;w,z=B
        if dbl:
            h,r=div(sub(f,mul(v,v)),u);assert not r
            k=rem(mul(h,inverse(scale(v,2),u)),u)
        else:
            k=rem(mul(sub(z,v),inverse(u,w)),w)
        return reduce(mul(u,w),sub(v,scale(mul(k,u),-1)))
    L=prod(-x for x in s[1:]);f=(1,)
    for i in s[1:]:f=mul(f,(-L//i,1))
    y=L**2%M
    pts={1:((0,1),(y,))}
    seen={}
    def test(n,V):
        u,v=V
        if len(u)!=3 or (u[1]**2-4*u[0])%p==0:return
        try:iv=inverse(scale(v,2),u)
        except BadChart:return
        key=tuple(x%p for x in (*u[:2],*(v+(0,)*(2-len(v)))))
        if key in seen:
            j,(w,z)=seen[key]
            du=tuple((u[i]-w[i])//p for i in range(2))
            t=rem(mul((0,1),mul(du,iv)),u)
            J=-(t[1] if len(t)>1 else 0)%p
            if J:return j,n,(w,z),(u,v),J
        else:seen[key]=n,V
    def inspect(i,V):
        for j,W in ((i,V),(-i,(V[0],scale(V[1],-1)))):
            r=test(j,W)
            if r:return r
    # Compute small hot-start multiples from the Taylor series at P.
    v=[y]
    for n in range(2,9):
        j=n-1
        a=(f[j] if j<len(f) else 0)-sum(v[i]*v[j-i] for i in range(1,j))
        v.append(a*pow(2*y,-1,M)%M)
        try:pts[n]=reduce((0,)*n+(1,),tuple(v))
        except BadChart:continue
        cert=inspect(n,pts[n])
        if cert:return cert
    for n in range(9,limit+1):
        for i in range(n//2,0,-1):
            if i not in pts or n-i not in pts:continue
            if len(pts[i][0])<2 or len(pts[n-i][0])<2:continue
            try:D=add(pts[i],pts[n-i],i==n-i)
            except BadChart:continue
            pts[n]=D;break
        else:continue
        cert=inspect(n,D)
        if cert:return cert

# Controls use both a previously certified disk and independent quartets.
print("19-adic infinity-direction control:",direction((0,1,12,22,51,53),19,150),flush=True)
primes=(7,11,13,17,19,23,29,31)
dead=set();certs=[];hist=Counter()
for s in sorted(cover,key=lambda s:(-len(cover[s]),s[-1],s)):
    if cover[s]<=dead:continue
    ps=[p for p in primes if len({x%p for x in s})==6 and not allowed(s,p)]
    if not ps:continue
    r,descent=rankbound(s); hist[r]+=1
    if r>1:continue
    for p in ps:
        d=direction(s,p) if r else None
        if r and not d:continue
        new=sorted(cover[s]-dead);dead.update(new);certs.append(s)
        print("EXCLUSION",s,"rank bound",r,"descent (roots, primes, cumulative dimensions)",descent,
              "p",p,"finite admissible residues",allowed(s,p),
              "direction (m,n,mD,nD,J/p mod p)",d,"new IDs",new,flush=True)
        break
    if monotonic()-start>244:break
print("Excluded",len(dead),"of",len(models),"rank tests",sorted(hist.items()),
      "surviving IDs",sorted(set(range(len(models)))-dead),"canonical exclusions",certs,flush=True)
```
