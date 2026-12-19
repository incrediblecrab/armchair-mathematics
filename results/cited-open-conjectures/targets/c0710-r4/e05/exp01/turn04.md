```python
from math import gcd, isqrt, prod
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import Counter
from base64 import b85encode
from zlib import compress
from shutil import which
from importlib.util import find_spec
from time import monotonic
from sympy import factorint, primerange

start = monotonic()
print("Available tools:", {s:which(s) for s in ("g++","gp","sage","magma","Magma")})
print("Available modules:", {s:find_spec(s) is not None for s in ("cypari2","sage","flint","pysat")})

# Recover the quartet exclusions rather than treating the log's aggregate
# count as a rule list. Each quartet of an endpoint sextuple is necessary.
def insert(B,v):
    while v:
        j=v.bit_length()-1
        if j not in B:
            B[j]=v
            return
        v^=B[j]

@lru_cache(None)
def primes(n):
    return tuple(map(int,factorint(n)))

def val(n,p):
    assert n
    k=0
    while n%p==0:
        k+=1
        n//=p
    return k

@lru_cache(maxsize=400000)
def loc(n,p):
    if p==0: return int(n<0)
    k=val(n,p)
    u=n//p**k
    if p==2: return (k&1) | ({1:0,7:1,5:2,3:3}[u%8]<<1)
    return (k&1) | (int(pow(u%p,(p-1)//2,p)!=1)<<1)

def image(b,c,p):
    r=(0,b,c)
    d=1 if p==0 else 3 if p==2 else 2
    B={}
    for i,t in enumerate(r):
        f=[t-z for z in r]
        f[i]=prod(z for z in f if z)
        insert(B,loc(f[0],p) | loc(f[1],p)<<d)
    if p and len(B)<d:
        for den in ([1,4,16] if p==2 else [1]):
            if len(B)==d: break
            depth=max(val(den*z,p) for z in (b,c,c-b))
            for k in range(depth+4):
                if len(B)==d: break
                for t in r:
                    if len(B)==d: break
                    for u in range(1,9 if p==2 else p):
                        if not u%p: continue
                        x=den*t+u*p**k
                        f=(x,x-den*b,x-den*c)
                        if 0 in f: continue
                        a,h,j=(loc(z,p) for z in f)
                        if a^h^j==0:
                            insert(B,a | h<<d)
                            if len(B)==d: break
    return d,tuple(sorted(B.values())) if len(B)==d else None

@lru_cache(None)
def ann(d,span):
    return tuple(h for h in range(1,1<<(2*d))
                 if not any((h&v).bit_count()&1 for v in span))

@lru_cache(None)
def rank_upper(b,c):
    ps=sorted({2}.union(primes(b),primes(c),primes(c-b)))
    gen=[-1]+ps
    B={}
    for p in [0]+ps:
        d,span=image(b,c,p)
        if span is None: continue
        col=[loc(z,p) for z in gen]
        col += [z<<d for z in col]
        for h in ann(d,span):
            insert(B,sum(((h&z).bit_count()&1)<<j for j,z in enumerate(col)))
    return 2*len(gen)-len(B)-2

@lru_cache(None)
def sqscale(n):
    return prod(p**(2*(val(n,p)//2)) for p in primes(n))

goodprimes=tuple(map(int,primerange(3,260)))
@lru_cache(None)
def order_mod(p,b,c):
    return 1+sum(1 if not (v:=x*(x-b)*(x-c)%p) else
                 2*int(pow(v,(p-1)//2,p)==1) for x in range(p))

@lru_cache(None)
def tors_bound(b,c):
    g=0
    for p in goodprimes:
        if b*c*(c-b)%p:
            g=gcd(g,order_mod(p,b%p,c%p))
            if g==4: break
    return g

def israt2(t):
    return t>=0 and isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator

def quartet(u,v,w):
    # y^2=x(x+u)(x+v)(x+w) maps via X=uvw/x, Y=uvw*y/x^2
    # to Y^2=(X+uv)(X+uw)(X+vw). X=0 is an infinity, not a ratio.
    roots=(-v*w,-u*w,-u*v)
    b,c=roots[1]-roots[0],roots[2]-roots[0]
    scale=sqscale(gcd(b,c))
    b,c=b//scale,c//scale
    rk=rank_upper(b,c)
    if rk: return rk,None
    g=tors_bound(b,c)
    aa=-sum(roots)
    bb=sum(i*j for i,j in combinations(roots,2))
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P; z,t=Q
        if x==z and y==-t: return None
        m=F(t-y,z-x) if x!=z else F(3*x*x+2*aa*x+bb,2*y)
        h=m*m-aa-x-z
        return h,m*(x-h)-y
    two=[None]+[(F(z),F(0)) for z in roots]
    P=(F(0),F(u*v*w))
    G=set(two)
    R=P
    while R not in G:
        G.update(add(R,T) for T in two)
        R=add(R,P)
        assert len(G)<=g
    # Full rational 2-torsion: Mazur permits orders 4,8,12,16 only.
    possible=[n for n in (4,8,12,16) if g%n==0 and n%len(G)==0]
    assert possible
    if max(possible)!=len(G): return 0,None
    ratios=set()
    for R in G:
        if R is None or R[0]==0: continue
        x=F(u*v*w,R[0])
        # Include decreasing as well as increasing progressions, since
        # we will also use reflected copies of each quartet.
        if (x>0 or x < -w) and all(israt2(x*(x+s)) for s in (u,v,w)):
            ratios.add(x)
    return 0,tuple(sorted(ratios))

@lru_cache(None)
def hits(x):
    A,D=x.numerator,x.denominator
    return tuple(k for k in range(53) if isqrt(A*(A+D*k))**2==A*(A+D*k))

def canon(u,v,w):
    d=gcd(gcd(u,v),w)
    u,v,w=u//d,v//d,w//d
    return min((u,v,w),(w-v,w-u,w))

shapes=[(u,v,w) for w in range(3,53) for u,v in combinations(range(1,w),2)
        if (u,v,w)==canon(u,v,w)]
bits=bytearray((len(shapes)+7)//8)
blocked=set()
E={0,1,51,52}
stats=Counter()
rank_hist=Counter()
ratio_examples=[]
wins=set()
max_anchor_score=0
for h,(u,v,w) in enumerate(shapes):
    rk,xs=quartet(u,v,w)
    rank_hist[rk]+=1
    if xs is None:
        stats["unresolved positive rank upper bound" if rk else "incomplete torsion list"]+=1
        continue
    stats["complete, nonempty" if xs else "complete, empty"]+=1
    shape_wins=set()
    for x in xs:
        for y in (x,-w-x):
            for d in range(1,52//w+1):
                for t in range(53-d*w):
                    z=d*y-t
                    if z<=0: continue
                    H=hits(z)
                    if E.issubset(H):
                        max_anchor_score=max(max_anchor_score,len(H))
                        if len(H)>=13:
                            shape_wins.add((z.numerator**2,z.numerator*z.denominator,H))
    if xs and len(ratio_examples)<10:
        ratio_examples.append(((u,v,w),tuple(map(str,xs))))
    if shape_wins:
        wins.update(shape_wins)
    else:
        blocked.add((u,v,w))
        bits[h//8]|=1<<(h%8)

print("Canonical primitive quartet shapes",len(shapes),"rank upper bounds",dict(sorted(rank_hist.items())))
print("Outcomes",dict(stats),"examples of complete nonempty lists",ratio_examples)
print("Maximum among endpoint-compatible finite-ratio placements",
      max_anchor_score or "no such placement","wins",sorted(wins))
placements=0
for w in range(3,53):
    for u,v in combinations(range(1,w),2):
        if canon(u,v,w) in blocked: placements+=53-w
print("Winning-pattern quartet exclusions in 0..52:",placements)
print("Quartet shape bits (zlib, then base85):",b85encode(compress(bytes(bits),9)).decode())

def bad_four(S):
    for a,b,c,d in combinations(sorted(S),4):
        if canon(b-a,c-a,d-a) in blocked: return True
    return False

# All AP subwindows of length <=52 use the finite equality theorem
# from length 6 on; use Fermat at 4 and its immediate bound at 5.
bench=hits(F(1,24))
caps=[0,1,2,3,3,4]+[sum(k<n for k in bench) for n in range(6,53)]
windows={}
for n in range(4,53):
    for step in range(1,52//(n-1)+1):
        for t in range(53-(n-1)*step):
            S={t+k*step for k in range(n)}
            c=caps[n]-len(E&S)
            mask=sum(1<<j for j in S-E)
            if c<min(9,mask.bit_count()):
                windows[mask]=min(c,windows.get(mask,9))
print("Distinct nonvacuous endpoint-reduced window bounds",len(windows))
small=[(m,c) for m,c in windows.items() if c<=2]
mirrors={2,6,7,8,13,17,24,25}
pairstats=Counter()
degree=Counter()
singlebad=[i for i in range(2,51) if bad_four(E|{i}) or
           any(((1<<i)&m).bit_count()>c for m,c in small)]
for i,j in combinations(range(2,51),2):
    quartet_bad=bad_four(E|{i,j})
    mirror_bad=i+j==52 and i in mirrors
    window_bad=any((((1<<i)|(1<<j))&m).bit_count()>c for m,c in small)
    pairstats[(quartet_bad,mirror_bad,window_bad)]+=1
    if not (quartet_bad or mirror_bad or window_bad):
        degree[i]+=1; degree[j]+=1
print("Single interior positions excluded already:",singlebad)
print("Pair counts by (quartet,mirror,subwindow) exclusion:",dict(sorted(pairstats.items())))
print("Endpoint pair compatibility degrees:",[(i,degree[i]) for i in range(2,27)])
print("Seconds",round(monotonic()-start,2))
```
