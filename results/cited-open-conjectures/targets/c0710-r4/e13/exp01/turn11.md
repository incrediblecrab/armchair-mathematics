```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from time import monotonic
import base64, zlib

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

@lru_cache(maxsize=30000)
def factors(n):
    f=[];d=2
    while d*d<=n:
        if n%d==0:
            f.append(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:f.append(n)
    return tuple(f)

def model(s):
    choices=[]
    for a in s:
        v=[a-j for j in s if j!=a];L=prod(v)
        roots=sorted(-L//x for x in v)
        g=gcd(*(x-roots[0] for x in roots)); h=1
        for p in factors(g):
            while g%(p*p)==0:g//=p*p;h*=p
        e=tuple((x-roots[0])//(h*h) for x in roots)
        choices.append((e[-1],e))
    return min(choices)[1]

def insert(basis,v):
    while v:
        j=v.bit_length()-1
        if j not in basis:
            basis[j]=v;return
        v^=basis[j]

@lru_cache(maxsize=250000)
def loc(p,x):
    assert x
    v=0
    while x%p==0:x//=p;v^=1
    u=(x%8)//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1)
    return v+2*u

@lru_cache(None)
def hil(p,a,b):
    if p==2:return (((a>>1)&(b>>1))^(a&(b>>1))^(a&(b>>2))^
                     (b&(a>>1))^(b&(a>>2)))&1
    return ((a&b&((p-1)//2))^(a&(b>>1))^(b&(a>>1)))&1

def rankbound(s):
    e=model(s)
    dif=[y-x for x,y in combinations(e,2)]
    primes=sorted({2}.union(*(factors(d) for d in dif)))
    gens=(-1,*primes); n=len(gens)
    rows={}
    for j in range(n):insert(rows,sum(1<<(j+i*n) for i in range(5)))
    for w in range(1,32):
        if not ((w&30).bit_count()%2 or (w&24).bit_count()%2):
            insert(rows,sum(1<<(i*n) for i in range(5) if w>>i&1))
    missing=[]
    for j,p in enumerate(primes,1):
        k=3 if p==2 else 2
        want=6 if p==2 else 4
        basis={}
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
        while len(basis)<want and scale<=8*p*p*dif[-1]+8*p*p*e[-1]:
            for r in e:
                for u in (range(1,8,2) if p==2 else range(1,p)):sample(r+scale*u)
                if len(basis)==want:break
            scale*=p
        assert len(basis)<=want
        if len(basis)<want:missing.append((p,want-len(basis)))
        v=[loc(p,g) for g in gens]
        R=[sum(hil(p,u,z)<<j for j,z in enumerate(v)) for u in range(1<<k)]
        for w in basis.values():
            insert(rows,sum(R[(w>>(k*i))% (1<<k)]<<(n*i) for i in range(5)))
        for i in range(5):
            if all((e[i]-e[h])%p for h in range(5) if h!=i):
                insert(rows,1<<(n*i+j))
    r=5*n-len(rows)-4
    assert r>=0
    return r,missing

for s in ((0,1,4,5,6,14),(0,1,12,22,51,53),(0,13,15,18,31,51),
          (0,1,5,7,8,19),(0,9,12,13,22,38)):
    r,m=rankbound(s)
    print("Descent control",s,model(s),r,m,flush=True)
    assert r<=1

# Test all sextuples of the rigidity survivors and unrestricted models,
# not just sextuples that happen to have a small finite rational point.
priority={10,11,12,13,14,15,19,20}
ordered=sorted(cover,key=lambda s:(not bool(priority&cover[s]),-len(cover[s]),s[-1],s))
hist=Counter(); low={}; tested=Counter(); bymodel=defaultdict(Counter); partial=Counter()
for i,s in enumerate(ordered,1):
    if monotonic()-start>252:break
    r,miss=rankbound(s)
    for entry in miss:partial[entry]+=1
    hist[r]+=1
    for j in cover[s]:
        tested[j]+=1;bymodel[j][r]+=1
    if r<=1:low[s]=r
    if i%4000==0:
        print("Completed",i,"of",len(ordered),"rank bounds",sorted(hist.items()),
              "elapsed",round(monotonic()-start,1),flush=True)
print("Total sextuple descents",sum(hist.values()),"of",len(ordered),
      "rank upper bounds",sorted(hist.items()),"incomplete local-image counts",partial,flush=True)
for j in range(len(models)):
    print("MODEL",j,"tested/distinct",tested[j],len({shape(t) for t in combinations(models[j],6)}),
          "rank bounds 0,1,2",tuple(bymodel[j][r] for r in (0,1,2)))
for r in (0,1):
    ss=sorted(s for s in low if low[s]==r)
    raw=bytes(x for s in ss for x in s[1:])
    print("Rank bound",r,"shapes",len(ss),"five bytes per six-shape, omit initial zero:",
          base64.b85encode(zlib.compress(raw,9)).decode(),flush=True)
```
