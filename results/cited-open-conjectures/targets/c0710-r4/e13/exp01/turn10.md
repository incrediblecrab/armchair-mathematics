```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt, prod
from time import monotonic

start=monotonic()
def sq(n): return n>=0 and isqrt(n)**2==n
def shape(t):
    w=tuple(x-t[0] for x in t); g=gcd(*w)
    w=tuple(x//g for x in w)
    return min(w,tuple(w[-1]-x for x in w[::-1]))

B={i for i in range(57) if sq(1+24*i)}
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
    for t in combinations(v,6):cover[shape(t)].add(j)

# Exact rational points on y^2=prod(z-s). Small-height searches only give
# lower bounds on #C(Q), unless the Coleman bound is reached.
P=(5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61)
qr={p:{i*i%p for i in range(p)} for p in P}
UV=[(u,v) for v in range(1,33) for u in range(-96,145) if gcd(u,v)==1]
N=len(UV); full=(1<<N)-1
filters=[]
for p in P:
    neg=[];zero=[]
    for s in range(57):
        n=bytearray((N+7)//8);z=bytearray(len(n))
        for j,(u,v) in enumerate(UV):
            a=(u-s*v)%p
            if a==0:z[j>>3]|=1<<(j&7)
            elif a not in qr[p]:n[j>>3]|=1<<(j&7)
        neg.append(int.from_bytes(n,'little'));zero.append(int.from_bytes(z,'little'))
    filters.append((neg,zero))

def points(s):
    m=full
    a,b,c,d,e,f=s
    for n,z in filters:
        m &= ~(n[a]^n[b]^n[c]^n[d]^n[e]^n[f]) | z[a]|z[b]|z[c]|z[d]|z[e]|z[f]
    out=[]
    while m:
        h=m&-m;m^=h;u,v=UV[h.bit_length()-1]
        k=prod(u-i*v for i in s)
        if k>0 and sq(k):out.append((u,v))
    return out

def conditions(s,pts):
    if not pts:return []
    for u,v in pts:
        x=[i*v-u for i in s]
        if all(sq(a*x[0]) for a in x):return []
    cand=[]
    for p in P:
        res={x%p for x in s}
        if len(res)<6:continue
        chars=[prod((x-i)%p for i in s)%p for x in range(p)]
        Fp=8+2*sum(x!=0 and x in qr[p] for x in chars)
        if 8+2*len(pts)==Fp+2:
            cand.append(('complete',p,Fp))
            continue
        if any(len({(x-y)%p in qr[p] for y in res if (x-y)%p})==1 for x in range(p)):continue
        # Square ratios force z into an infinity disk. A pair of rational
        # points colliding in a finite residue disk forces an annihilating
        # differential to vanish there, hence not at either infinity.
        finite=[u*pow(v,-1,p)%p for u,v in pts if v%p]
        if res.intersection(finite) or len(set(finite))!=len(finite):
            cand.append(('collision',p,Fp))
    return cand

def rankrows(rows):
    a={}
    for x in rows:
        while x:
            k=x.bit_length()-1
            if k not in a:
                a[k]=x;break
            x^=a[k]
    return len(a)

@lru_cache(None)
def primef(n):
    ans=[];d=2
    while d*d<=n:
        if n%d==0:
            ans.append(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:ans.append(n)
    return tuple(ans)

def rankbound(s):
    # Split odd-degree model X=L/(z-anchor), with L=prod(anchor-s_i);
    # changing L's sign would instead twist this monic model.
    choices=[]
    for a in s:
        t=[a-i for i in s if i!=a];L=prod(t)
        e=sorted(-L//x for x in t)
        g=gcd(*(x-e[0] for x in e))
        h=1
        for p in primef(g):
            while g%(p*p)==0:g//=p*p;h*=p
        e=tuple((x-e[0])//(h*h) for x in e)
        choices.append((e[-1],e))
    _,e=min(choices)
    diff=[y-x for x,y in combinations(e,2)]
    primes=sorted({2}.union(*(primef(d) for d in diff)))
    gens=(-1,*primes); n=len(gens)
    rows=[sum(1<<(j+i*n) for i in range(5)) for j in range(n)]
    # Real Kummer signs span 01111 and 00011 in increasing root order.
    for w in range(1,32):
        if (w&30).bit_count()%2==0 and (w&24).bit_count()%2==0:
            rows.append(sum(1<<(i*n) for i in range(5) if w>>i&1))
    dims=[]
    for p in primes:
        k=3 if p==2 else 2
        @lru_cache(None)
        def loc(x):
            v=0
            while x%p==0:x//=p;v^=1
            u=(x%8)//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1)
            return v|(u<<1)
        def hil(a,b):
            if p==2:
                return (((a>>1)&(b>>1))^(a&(b>>1))^(a&(b>>2))^
                        (b&(a>>1))^(b&(a>>2)))&1
            return ((a&b&((p-1)//2))^(a&(b>>1))^(b&(a>>1)))&1
        basis={}
        def sample(h,den=1):
            t=[h-den*r for r in e]
            if 0 in t:
                j=t.index(0);t[j]=prod(t[:j]+t[j+1:])
            a,b,c,d,f=v=tuple(loc(y) for y in t)
            if a^b^c^d^f:return
            w=sum(x<<(k*i) for i,x in enumerate(v))
            while w:
                l=w.bit_length()-1
                if l not in basis:basis[l]=w;break
                w^=basis[l]
        for x in e:sample(x)
        if p==2:
            for u in range(1,16,2):sample(u,4)
        scale=1
        while scale<=8*p*p*max(diff) and len(basis)<(6 if p==2 else 4):
            for r in e:
                for u in (range(1,8,2) if p==2 else range(1,p)):sample(r+scale*u)
                if len(basis)==(6 if p==2 else 4):break
            scale*=p
        assert len(basis)<=(6 if p==2 else 4)
        dims.append(len(basis))
        # Local Kummer images are isotropic under the product Hilbert
        # pairing. Even a partial sampled image gives VALID upper bounds.
        c=[loc(g) for g in gens]
        for w in basis.values():
            v=[(w>>(k*i))% (1<<k) for i in range(5)]
            rows.append(sum(hil(v[i],c[j])<<(i*n+j) for i in range(5) for j in range(n)))
        # Odd valuation in a single isolated root coordinate is impossible.
        # Equivalently: this branch class has good unramified coordinate.
        for i in range(5):
            if all((e[i]-e[j])%p for j in range(5) if j!=i):
                rows.append(1<<(n*i+gens.index(p)))
        loc.cache_clear()
    bound=5*n-rankrows(rows)-4
    assert bound>=0
    return bound,e,tuple(primes),tuple(dims)

print("Masks / sextuple shapes",len(models),len(cover),flush=True)
candidates=[]
for s in sorted(cover,key=lambda s:(-len(cover[s]),s[-1],s)):
    pts=points(s)
    C=conditions(s,pts)
    if C:candidates.append((s,pts,C))
print("Rank-test candidates",len(candidates),"elapsed",round(monotonic()-start,1),flush=True)

dead=set();hist=Counter()
for s,pts,C in candidates:
    if monotonic()-start>258:break
    if cover[s]<=dead:continue
    r,e,pr,di=rankbound(s);hist[r]+=1
    if r<=1:
        new=sorted(cover[s]-dead);dead.update(new)
        print("CERTIFIED SEXTUPLE",s,"rank bound",r,"integral roots",e,"bad primes",pr,
              "local dimensions",di,"finite nonbranch z found",pts,"criteria",C,
              "newly excluded model IDs",new,flush=True)
print("Rank histogram (targeted)",sorted(hist.items()),"excluded model IDs",sorted(dead),
      "surviving models",[(j,v) for j,v in enumerate(models) if j not in dead],flush=True)
```
