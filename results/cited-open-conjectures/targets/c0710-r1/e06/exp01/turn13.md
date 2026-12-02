```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import factorint, primerange

# The 21 exhaustive twelve-hit bases from turn 12. Excluding a base excludes
# every placement of a thirteenth hit, including placements outside its hull.
bases = [
(0,6,7,16,23,26,30,33,40,49,50,56),(0,3,6,15,16,26,30,40,41,50,53,56),
(0,4,8,10,11,22,32,43,44,46,50,54),(0,1,3,12,16,19,33,36,40,49,51,52),
(0,5,10,21,22,27,28,33,34,45,50,55),(0,1,5,10,22,27,28,33,45,50,54,55),
(0,1,10,17,20,27,28,35,38,45,54,55),(0,1,5,10,17,27,28,38,45,50,54,55),
(0,1,5,8,14,27,28,41,47,50,54,55),(0,2,3,10,13,24,27,38,41,48,49,51),
(0,3,6,16,18,25,30,37,39,49,52,55),(0,3,4,6,18,25,30,37,49,51,52,55),
(0,3,6,10,16,25,30,39,45,49,52,55),(0,2,3,10,13,23,28,38,41,48,49,51),
(0,4,7,9,13,25,30,42,46,48,51,55),(0,2,8,11,18,23,30,35,42,45,51,53),
(0,2,8,9,11,23,30,42,44,45,51,53),(0,2,8,9,11,21,32,42,44,45,51,53),
(0,2,6,9,11,21,32,42,44,47,51,53),(0,1,3,10,12,22,33,43,45,52,54,55),
(0,3,12,13,17,19,34,36,40,41,50,53)]
def shape(s):
    v = tuple(i-s[0] for i in s)
    g = gcd(*v)
    v = tuple(i//g for i in v)
    return min(v,tuple(v[-1]-i for i in reversed(v)))

inc = defaultdict(set)
for j,base in enumerate(bases):
    for s in combinations(base,6):
        inc[shape(s)].add(j)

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
    n=0
    while v%p==0:
        n^=1
        v//=p
    if p==2: return n | ((((v-1)//2)&1)<<1) | ((((v*v-1)//8)&1)<<2)
    return n | (int(pow(v%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    u,v=a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1) ^ (u*(b>>2)) ^ (v*(a>>2))
    return (u*v*((p-1)//2) ^ u*(b>>1) ^ v*(a>>1))&1

@lru_cache(None)
def supp(n): return tuple(map(int,factorint(n)))

def descend(I):
    K=prod(I[1:])
    raw=sorted(-K//i for i in I[1:])
    r=raw[0]
    h=prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(x-r for x in raw))).items())
    e=tuple((x-r)//(h*h) for x in raw)
    dif=[v-u for u,v in combinations(e,2)]
    S=sorted({2}.union(*(supp(d) for d in dif)))
    G,rows=[-1]+S,{}
    detail=[]
    for p in [0]+S:
        L=1 if not p else 3 if p==2 else 2
        goal=2 if not p else 6 if p==2 else 4
        B={}
        def take(b):
            assert b[0]^b[1]^b[2]^b[3]^b[4]==0
            ins(B,sum(t<<(j*L) for j,t in enumerate(b[:4])))
        for t in e:
            a=[t-x for x in e]
            a[a.index(0)]=prod(n for n in a if n)
            take(tuple(loc(n,p) for n in a))
        if p and len(B)<goal:
            levels=set(range(-3,4))
            for d in dif:
                k=0
                while d%p==0:
                    d//=p
                    k+=1
                levels.update(range(max(0,k-2),k+5))
            for k in sorted(levels):
                if len(B)==goal: break
                den,step=p**max(-k,0),p**max(k,0)
                for t in e:
                    if len(B)==goal: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a=[den*(t-x)+step*u for x in e]
                        if 0 in a: continue
                        b=[loc(n,p)^loc(den,p) for n in a]
                        if not (b[0]^b[1]^b[2]^b[3]^b[4]): take(b)
                        if len(B)==goal: break
        assert len(B)<=goal
        old=len(rows)
        for w in B.values():
            b=[(w>>(j*L))%2**L for j in range(4)]
            f=b[0]^b[1]^b[2]^b[3]
            ins(rows,sum(hil(loc(g,p),t^f,p)<<(j*len(G)+i)
                         for j,t in enumerate(b) for i,g in enumerate(G)))
        detail.append((p,len(B),len(rows)-old))
    ub=4*len(G)-len(rows)-4
    assert ub>=0
    return ub,(e,K,r,h,S,detail)

def useful_primes(model,ub):
    e,K,r,h,S,detail=model
    x0=F(-r,h*h)
    y0=F(K*K,h**5)
    assert y0*y0==prod(x0-t for t in e)
    G=[-1]+S
    def code(x):
        a=[x-t for t in e]
        if 0 in a: a[a.index(0)]=prod(q for q in a if q)
        out=0
        for j,q in enumerate(a[:4]):
            v=q.numerator*q.denominator
            m,v=int(v<0),abs(v)
            for k,p in enumerate(S,1):
                while v%p==0:
                    v//=p
                    m^=1<<k
            assert isqrt(v)**2==v
            out|=m<<(j*len(G))
        return out
    # Crucial restriction: if all six terms are squares then every (t+i)/t
    # is a square. Thus X-e_i = K/(i*h²) * (t+i)/t has EXACTLY the Kummer
    # class of x0, the image of the original points at infinity. Unlike the
    # other 31 classes this one cannot simply be excluded by an empty fiber.
    anchor=code(x0)
    classes={0}
    for x in [*e,x0]:
        g=code(F(x))
        classes|={c^g for c in classes}
    if len(classes)!=2**(ub+4): return None
    primes=[]
    for p in primerange(5,252):
        if p in S or not (y0.numerator*y0.denominator)%p: continue
        sq={v*v%p for v in range(p)}
        bits=sum(int(g%p not in sq)<<k for k,g in enumerate(G))
        target=sum(((((anchor>>(j*len(G)))&bits).bit_count())&1)<<j for j in range(4))
        known={None,*[x%p for x in e],x0.numerator*pow(x0.denominator,-1,p)%p}
        fiber={None} if not target else set()
        for x in range(p):
            a=[(x-t)%p for t in e]
            if prod(a)%p not in sq: continue
            if 0 in a: a[a.index(0)]=prod(q for q in a if q)%p
            if sum(int(q not in sq)<<j for j,q in enumerate(a[:4]))==target:
                fiber.add(x)
        if fiber<=known:
            primes.append((p,tuple(sorted(-1 if x is None else x for x in fiber))))
            if len(primes)==5: break
    return primes

# Prefer short, frequently repeated sextets. Keep two independent choices
# per base, so a failed local Chabauty chart need not stall the sieve.
order=sorted(inc,key=lambda i:(i[-1]>28,-len(inc[i]),i[-1],i))
hits=Counter()
rankhist=Counter()
selected=[]
for I in order:
    if min(hits[j] for j in inc[I])>=2: continue
    ub,m=descend(I)
    rankhist[ub]+=1
    if ub<=1:
        ps=useful_primes(m,ub)
        if ps:
            selected.append((I,sorted(inc[I]),ub,ps))
            hits.update(inc[I])
    if len(hits)==len(bases) and min(hits.values())>=2: break
    if sum(rankhist.values())==1500: break

print("tested rank bounds",sorted(rankhist.items()),"bases with candidate",len(hits),"/21")
for I,js,ub,ps in selected:
    print("I",I,"base IDs",js,"rank <=",ub,"candidate Chabauty primes",ps)
print("bases lacking candidates",sorted(set(range(21))-hits.keys()))
left=set(hits)
chosen=[]
while left:
    I,js,ub,ps=max(selected,key=lambda v:(len(left&set(v[1])),-v[0][-1],-v[3][0][0]))
    chosen.append((I,sorted(left&set(js))))
    left-=set(js)
print("priority for certification",chosen)
```
