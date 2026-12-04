```python
from itertools import combinations
from functools import reduce
from collections import Counter, defaultdict
from math import gcd, isqrt
from time import monotonic
import sympy as sp

# All 28 chords and the four additional reflection axes of a regular octagon.
# h=z is the singleton. Arithmetic below is in Z[sqrt(2)].
O=(0,0); I=(1,0); T=(1,1)
def neg(x): return (-x[0],-x[1])
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def mul(x,y): return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sign(x):
    a,b=x
    if not b: return (a>0)-(a<0)
    if a*b>=0: return 1 if b>0 else -1
    return (1 if a>0 else -1)*(1 if a*a>2*b*b else -1)
def canon(v):
    u=next(x for x in v if x!=O)
    v=tuple(mul(x,(u[0],-u[1])) for x in v)
    g=gcd(*(a for x in v for a in x))
    if next(x for x in v if x!=O)[0]<0: g=-g
    return tuple((a//g,b//g) for a,b in v)
def cross(u,v):
    return canon(tuple(sub(mul(u[(i+1)%3],v[(i+2)%3]),
                           mul(u[(i+2)%3],v[(i+1)%3])) for i in range(3)))
def dot(u,v):
    return reduce(add,(mul(a,b) for a,b in zip(u,v)),O)
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v
def isprime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
V=[(T,I),(I,T),(neg(I),T),(neg(T),I),(neg(T),neg(I)),
   (neg(I),neg(T)),(I,neg(T)),(T,neg(I))]
V=[p+(I,) for p in V]
labels=list(combinations(range(8),2))+[('axis',i) for i in range(4)]
P=[cross(V[i],V[j]) for i,j in labels[:28]]
P += [cross((O,O,I),tuple(add(x,y) for x,y in zip(V[i],V[i+1]))) for i in range(4)]
assert len(set(P))==32
G=[]
for d in (-1,1):
    for k in range(8):
        def image(e):
            i,j=e
            if i=='axis': return ('axis',(k+d*j-(d<0))%4)
            return tuple(sorted(((k+d*i)%8,(k+d*j)%8)))
        G.append([1<<labels.index(image(e)) for e in labels])

n=len(P); E=(1<<n)-1; H=1<<n
F=defaultdict(int); vertex={}
for i,j in combinations(range(n),2):
    v=cross(P[i],P[j]); F[v]|=(1<<i)|(1<<j); vertex[i,j]=v
parallel=[1<<i for i in range(n)]
rich=[0]*n
pair=[[0]*n for _ in P]
aff=set()
for v,f in F.items():
    finite=v[2]!=O
    for i,j in combinations(bits(f),2):
        pair[i][j]=pair[j][i]=f
        if not finite:
            parallel[i]|=1<<j; parallel[j]|=1<<i
        if not finite or f.bit_count()>=3:
            rich[i]|=1<<j; rich[j]|=1<<i
    if not finite: continue
    base=sum(1<<l for l in range(n) if sign(dot(v,P[l]))*sign(v[2])>0)
    for i in bits(f):
        side=sum(1<<j for j in bits(f) if
                 sign(sub(mul(P[i][0],P[j][1]),mul(P[i][1],P[j][0])))>0)
        for sector in (base|side,base|(f^side^(1<<i))):
            aff.add(sector); aff.add(sector|(1<<i))
assert len(aff)==1+n+sum(f.bit_count()-1 for v,f in F.items() if v[2]!=O)
print("ambient affine chambers",len(aff),"directions",len(set(parallel)),flush=True)

def is_lattice(masks):
    m=sorted(masks)
    filters={sum(1<<j for j,y in enumerate(m) if x&y==x) for x in m}
    return all((f&g) in filters for f,g in combinations(filters,2))

def screen(R,B,detail=False):
    a,b=R.bit_count(),B.bit_count()
    sel=R|B; d=a+b
    A={x&sel for x in aff}
    assert len(A)==(a+1)*(b+1)
    Q=tuple(min(i,a,b,d-i)+1 for i in range(d+1))
    candidates=good=0; hits=[]; spectra=set()
    for s in sorted(A):
        if not detail and (s^sel) not in A: continue
        masks={s^x for x in A}
        U=Counter(x.bit_count() for x in masks)
        u=tuple(U[i] for i in range(d+1))
        if detail: spectra.add(u)
        if u!=Q: continue
        candidates+=1
        if is_lattice(masks|{H|(sel^x) for x in masks}):
            good+=1; hits.append(s)
            if not detail: break
    if detail:
        t=sp.symbols('t')
        factors={sp.Poly(t,t),sp.Poly(1+t,t)}
        polys=spectra|{Q}
        for u in polys:
            for v in (u,u[::-1]):
                f=sp.Poly.from_list(list(v[::-1]),t)
                factors.update(g.monic() for g,e in f.factor_list()[1])
        # Normalize coefficient domains before deduplicating.
        M=sum(len(c)-1 for c in {tuple(f.monic().all_coeffs()) for f in factors})-1
        print("detail R,B",tuple(labels[i] for i in bits(R)),tuple(labels[i] for i in bits(B)),
              "positive chambers / U types / matches / lattice matches",len(A),len(spectra),
              candidates,good,"good base masks",hits,"M,k",M,M+2,flush=True)
    return bool(good)

start=monotonic()
for a in (4,6,10):
    if monotonic()-start>200: break
    seen=set(); counts=Counter(); samples={}; tested=0; complete=True
    def red(R,available,need):
        if not need:
            yield R
            return
        while available.bit_count()>=need:
            v=available&-available; available^=v; i=v.bit_length()-1
            yield from red(R|v,available&rich[i],need-1)
    for R in red(0,E,a):
        if monotonic()-start>200:
            complete=False; break
        if R in seen: continue
        ri=tuple(bits(R))
        seen.update(sum(g[i] for i in ri) for g in G)
        if all(parallel[i]==parallel[ri[0]] for i in ri): continue
        tested+=1
        sec=set(pair[i][j] for i,j in combinations(ri,2) if not parallel[i]>>j&1)
        available=E & ~reduce(int.__or__,(parallel[i] for i in ri))
        if any(not(f&available) for f in sec): continue
        good={i:sum(1<<j for j in bits(available) if i!=j and
                    (parallel[i]>>j&1 or (pair[i][j]&R).bit_count()==1))
              for i in bits(available)}
        def blue(B,X,missing):
            size=B.bit_count()
            if size>=a and isprime(size+1) and not missing:
                first=(B&-B).bit_length()-1
                if B&~parallel[first]: yield B
            while X and size+X.bit_count()>=a:
                if any(not(f&X) for f in missing): break
                v=X&-X; X^=v; i=v.bit_length()-1
                yield from blue(B|v,X&good[i],tuple(f for f in missing if not f&v))
        for B in blue(0,available,tuple(sec)):
            b=B.bit_count(); counts[b]+=1
            if b not in samples: samples[b]=(R,B)
            if not screen(R,B):
                print("NEGATIVE SEED",R,B,flush=True); screen(R,B,True); raise SystemExit
    print("red size",a,"exhausted",complete,"nonparallel red representatives",tested,
          "seed tests by blue size",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
    for b,(r,s) in samples.items(): screen(r,s,True)
    if not complete or not seen: break
```
