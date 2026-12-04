```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, prod
from base64 import b85encode
from zlib import compress
from time import monotonic

start=monotonic()
E=(0,1,51,52)
priority=[(5,29),(4,47),(12,23),(5,46),(5,24),(22,23),(23,24),(19,23)]
pairs=[(i,j) for i,j in combinations(range(2,51),2) if i+j<=52]

def insert(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:
            B[k]=v
            return
        v^=B[k]

def rem(B,v):
    for k in sorted(B,reverse=True):
        if v>>k&1: v^=B[k]
    return v

def vp(n,p):
    assert n
    k=0
    while n%p==0:
        k+=1
        n//=p
    return k

@lru_cache(maxsize=400000)
def loc(n,p):
    assert n
    if not p: return int(n<0)
    k=vp(n,p)
    u=n//p**k
    if p==2: return (k&1)|({1:0,7:1,5:2,3:3}[u%8]<<1)
    return (k&1)|(int(pow(u%p,(p-1)//2,p)!=1)<<1)

def pack(cc,d):
    return sum(c<<(d*j) for j,c in enumerate(cc[:4]))

@lru_cache(None)
def root_unit(p,u):
    mod=64 if p==2 else p
    return next(t for t in range(1,mod) if t*t%mod==u)

def square_in_quadratic(A,B,D,p,N):
    # For F=A+B sqrt(D), if N=A^2-D B^2 is a square, the two
    # candidates (A+-sqrt(N))/2 have classes that differ by D.
    # F is square in the extension iff either candidate is square over Q_p.
    dc=loc(D,p)
    assert dc
    if not B: return loc(A,p) in (0,dc)
    assert N==A*A-D*B*B
    if loc(N,p): return False
    m=vp(N,p)//2
    mod=64 if p==2 else p
    t=p**m*root_unit(p,(N//p**(2*m))%mod)
    # Choose the sign with less cancellation. At 2 a square root modulo
    # 64 lifts to an actual root with the same residue modulo 32.
    v=min((v for v in (A+t,A-t) if v),key=lambda v:vp(v,p))
    return loc(2*v,p) in (0,dc)

def image(r,p):
    d=1 if not p else 3 if p==2 else 2
    target=2 if not p else 6 if p==2 else 4
    basis={}
    for i,t in enumerate(r):
        f=[t-z for z in r]
        f[i]=prod(v for v in f if v)
        insert(basis,pack([loc(v,p) for v in f],d))
    # X=0 is the image of either infinity on the original sextic.
    insert(basis,pack([loc(-z,p) for z in r],d))
    if len(basis)==target: return d,basis,"branch/known"
    assert p
    depth=max(vp(a-b,p) for a,b in combinations(r,2))
    offsets=range(1,9) if p==2 else range(1,p)
    for den in ([1,4,16] if p==2 else [1]):
        rr=tuple(den*z for z in r)
        for k in range(depth+vp(den,p)+4):
            step=p**k
            for z in rr:
                for u in offsets:
                    if not u%p: continue
                    f=[z+u*step-t for t in rr]
                    if 0 in f: continue
                    cc=[loc(v,p) for v in f]
                    if cc[0]^cc[1]^cc[2]^cc[3]^cc[4]: continue
                    insert(basis,pack(cc,d))
                    if len(basis)==target: return d,basis,"linear"
    Ds=(5,-1,-5,2,-2,10,-10) if p==2 else (
        (eta:=next(t for t in range(2,p) if pow(t,(p-1)//2,p)!=1)),p,p*eta)
    # A conjugate pair over Q_p(sqrt(D)) gives a Q_p-rational divisor.
    # Its Kummer coordinates are the norms of the five root differences.
    for den in ([1,4] if p==2 else [1]):
        rr=tuple(den*z for z in r)
        for k in range(depth+vp(den,p)+3):
            step=p**k
            for D in Ds:
                for z in rr:
                    for u in (range(8) if p==2 else range(min(p,4))):
                        a=[z+u*step-t for t in rr]
                        ns=[v*v-D*step*step for v in a]
                        cc=[loc(v,p) for v in ns]
                        vec=pack(cc,d)
                        if not rem(basis,vec) or cc[0]^cc[1]^cc[2]^cc[3]^cc[4]:
                            continue
                        A,B=1,0
                        for v in a:
                            A,B=A*v+B*step*D,A*step+B*v
                        if square_in_quadratic(A,B,D,p,prod(ns)):
                            insert(basis,vec)
                            if len(basis)==target: return d,basis,"quadratic"
    return d,None,"omitted"

smallps=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
def model(i,j):
    s=(1,i,j,51,52)
    C=prod(s)
    r=tuple(sorted(-C//v for v in s))
    return C,r

def descent(i,j):
    # x=a/q; X=C/x, V=C^2 Y/x^3. Then V^2=prod(X-r_l).
    # In the split odd-degree Jacobian descent the five squareclasses
    # have square product; the first four uniquely encode the class.
    C,r=model(i,j)
    ps=[p for p in smallps if p==2 or len({t%p for t in r})<5]
    assert all(all((a-b)%p for a,b in combinations(r,2))
               for p in smallps if p not in ps)
    # All root differences factor over primes <=52 by their formula.
    gen=[-1]+ps
    n=len(gen)
    constraints={}
    trace=[]
    local=[]
    for p in [0]+ps:
        d,B,method=image(r,p)
        local.append(method)
        if B is not None:
            cols=[rem(B,loc(z,p)<<(d*j)) for j in range(4) for z in gen]
            for k in range(4*d):
                insert(constraints,sum(((v>>k)&1)<<h for h,v in enumerate(cols)))
        trace.append(len(constraints))
    # J(Q)[2] has dimension 4. Incomplete local images were omitted,
    # never imposed, so the result remains an upper bound.
    ub=4*n-len(constraints)-4
    assert ub>=0
    return ub,(4*n,tuple([0]+ps),tuple(trace)),tuple(local)

hist=Counter()
methods=Counter()
results={}
for i,j in priority+[t for t in pairs if t not in priority]:
    ub,tr,local=descent(i,j)
    results[i,j]=ub
    hist[ub]+=1
    methods.update(local)
    if (i,j) in priority:
        C,r=model(i,j)
        print("Endpoint pair",(i,j),"C",C,"roots",r,"Jacobian rank upper bound",ub,
              "certificate (bits, places, cumulative ranks)",tr,"local image methods",local,flush=True)
    if len(results)%150==0:
        print("Processed",len(results),"rank bounds",dict(sorted(hist.items())),
              "seconds",round(monotonic()-start,1),flush=True)

assert len(results)==len(pairs)
print("All endpoint pairs up to reflection:",len(pairs),"rank upper bounds",dict(sorted(hist.items())))
print("Local image methods",dict(methods))
print("Rank <=1 among priority pairs",[(i,j,results[i,j]) for i,j in priority if results[i,j]<=1])
print("Rank bounds in lexicographic pair order (i+j<=52), zlib/base85:",
      b85encode(compress(bytes(results[t] for t in pairs),9)).decode())
print("Seconds",round(monotonic()-start,2))
```
