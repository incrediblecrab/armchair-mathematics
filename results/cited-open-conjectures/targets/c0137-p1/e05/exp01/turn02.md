```python
from fractions import Fraction as Q
from itertools import product
from math import gcd
from collections import Counter
import time
import numpy as np
import sympy as s

start = time.monotonic()
N = 100000
Gs = (16, 8, 4, 2)
x = s.Symbol("x")

# Phi_n(z) = Phi_rad(n)(z^h), h=n/rad(n). For odd squarefree k>1,
# Phi_k uses only odd d in its Mobius product; Phi_2k(w)=Phi_k(-w).
# The remaining radical 2 gives 1+w. Thus odd d alone suffice in
# both the argument bound and the exterior modulus-ratio bound.
L = Q(71, 100)
assert 1-L**2 > Q(7, 10)**2
# asin(u) <= u+(100/357)u^3, since
# (1/sqrt(1-u^2)-1)/u^2 = 1/(sqrt(1-u^2)*(1+sqrt(1-u^2))).
angle = L/(1-L**2) + Q(100,357)*L**3/(1-L**6)
assert angle < Q(157,100)
print("Odd-divisor argument bound at 71/100:", angle, flush=True)

def outer(G):
    def excludes(k):
        r = Q(k,100)
        q = 1/r
        low = 1-q**81/(1-q*q)
        if low <= 0:
            return False
        for d in range(1,81,2):
            low *= 1-q**d
        return r**G * low**2 > 1
    a,b = 100,400
    assert excludes(b)
    while b-a>1:
        k = (a+b)//2
        if excludes(k):
            b=k
        else:
            a=k
    # Product of three conjugate-pair moduli is 1; each exceeds L.
    return min(Q(b,100),1/L**2)

U = {G:outer(G) for G in Gs}
print("Strict radii:",{G:str(r) for G,r in U.items()},flush=True)

def inside(f,r):
    n=len(f)-1
    a,b=r.numerator,r.denominator
    h=[v*a**(n-i)*b**i for i,v in enumerate(f)]
    while len(h)>1:
        A,B=h[0],h[-1]
        if abs(B)>=abs(A):
            return False
        t=[A*h[i]-B*h[-1-i] for i in range(len(h)-1)]
        k=gcd(*t)
        h=[v//k for v in t]
    return True

def candidates(u):
    vertices=[(v,w,1/(v*w)) for v,w in product((L,u),repeat=2)
              if L<=1/(v*w)<=u]
    def bound(k):
        return int(max(2*sum(t**k for t in V) for V in vertices))
    A,B,C,E,D,H=map(bound,(1,2,3,-1,-2,-3))
    print("Forward and inverse Newton-sum bounds:",A,B,C,E,D,H,flush=True)
    out=[]
    for a in range(-A,A+1):
        for e in range(-E,E+1):
            for b in range((a*a-B+1)//2,(a*a+B)//2+1):
                for d in range((e*e-D+1)//2,(e*e+D)//2+1):
                    if (a,b)==(e,d):
                        continue
                    v,w=-a**3+3*a*b,-e**3+3*e*d
                    for c in range(max((v-C+2)//3,(w-H+2)//3),
                                   min((v+C)//3,(w+H)//3)+1):
                        if 2+b+d<=abs(a+c+e):
                            continue
                        f=(1,a,b,c,d,e,1)
                        neg=(1,-a,b,-c,d,-e,1)
                        if f>neg or not inside(f,u) or not inside(f[::-1],1/L):
                            continue
                        P=s.Poly.from_list(f,x,domain=s.ZZ)
                        if P.count_roots(-s.oo,s.oo)==0 and P.is_irreducible:
                            out.append(f)
                            if neg!=f:
                                out.append(neg)
    return sorted(out)

catalog=candidates(U[2])
bands={G:{f for f in catalog if inside(f,U[G])} for G in Gs}
print("Exhaustive annulus catalogues:",{G:len(F) for G,F in bands.items()},
      "elapsed",round(time.monotonic()-start,1),flush=True)

phi=np.arange(N+1,dtype=np.int64)
small=[]; ii=[]; jj=[]
for q in map(int,s.primerange(2,N+1)):
    phi[q::q]-=phi[q::q]//q
    if q*q<=N:
        small.append(q)
    else:
        ii.extend(range(q,N+1,q))
        jj.extend(range(1,N//q+1))
I,J=np.array(ii),np.array(jj)
cnt=np.bincount(phi[3:],minlength=N+1)
print("Unordered pairs per band:",
      {G:sum(int(cnt[g:] @ cnt[:-g]) for g in range(G,2*G,2)) for G in Gs},
      flush=True)

def inverses(a,p):
    layers=[]
    while len(a)>1:
        layers.append(a)
        if len(a)%2:
            a=np.append(a,1)
        a=(a[::2]*a[1::2])%p
    inv=np.array([pow(int(a[0]),-1,p)],dtype=np.int64)
    for a in reversed(layers):
        n=len(a)
        if n%2:
            a=np.append(a,1)
        t=np.empty(len(a),dtype=np.int64)
        t[::2]=(inv*a[1::2])%p
        t[1::2]=(inv*a[::2])%p
        inv=t[:n]
    return inv

def values(b,p):
    B=320
    a=np.array([pow(b,i,p) for i in range(B)],dtype=np.int64)
    c=np.array([pow(b,i*B,p) for i in range(N//B+1)],dtype=np.int64)
    num=((c[:,None]*a)%p).ravel()[:N+1]-1
    assert np.all(num[1:]!=0)
    den=np.ones(N+1,dtype=np.int64)
    for q in small:
        t=slice(1,N//q+1)
        y=den[q::q]*num[t]%p
        num[q::q]=num[q::q]*den[t]%p
        den[q::q]=y
    y=den[I]*num[J]%p
    num[I]=num[I]*den[J]%p
    den[I]=y
    return num*inverses(den,p)%p

def witnesses(f):
    for p in s.primerange(10**9,10**9+10000):
        for b in sorted(int(z)%p for z in s.Poly.from_list(f,x,modulus=p).ground_roots()):
            if s.n_order(b,p)>N:
                assert sum(c*pow(b,6-i,p) for i,c in enumerate(f))%p==0
                yield b,p
                break

def local(n,b,p):
    v=1
    for d in s.divisors(n):
        mu=int(s.mobius(n//d))
        if mu:
            v=v*pow((pow(b,int(d),p)-1)%p,mu,p)%p
    return v

# Process larger gaps first. Each F needs only one full-grid prime sieve:
# its allowed even gaps form [2,hi], and its sorted key encodes both
# Phi_n(b) and phi(n), so queries visit only admissible totient buckets.
hi={f:max(2*G-2 for G in Gs if f in bands[G]) for f in catalog}
work=sorted(catalog,key=lambda f:(-hi[f],f))
covered=Counter(); first=Counter(); second=Counter()
sample=None
hits2=[]
stride=1<<17
for k,f in enumerate(work,1):
    if time.monotonic()-start>260:
        print("Time checkpoint; first unprocessed F:",f,flush=True)
        break
    W=witnesses(f)
    b,p=next(W)
    v=values(b,p)
    if k==1:
        for n in (3,6,9,30,225,9973,65536,99999,100000):
            assert int(v[n])==local(n,b,p)
    keys=v[3:]*stride+phi[3:]
    order=np.argsort(keys)+3
    keys=keys[order-3]
    target=(p-v[order])*stride+phi[order]
    ix=np.searchsorted(keys,target+2)
    active=np.flatnonzero((ix<len(keys)) &
                          (keys[np.minimum(ix,len(keys)-1)]<=target+hi[f]))
    hits=[]
    for i in active:
        n=int(order[i])
        end=np.searchsorted(keys,target[i]+hi[f],side="right")
        for j in range(ix[i],end):
            m=int(order[j])
            g=int(phi[m]-phi[n])
            G=1<<(g.bit_length()-1)
            assert G in Gs and f in bands[G] and (int(v[n])+int(v[m]))%p==0
            first[G]+=1
            hits.append((G,n,m))
    if hits:
        b2,p2=next(W)
        for G,n,m in hits:
            rem=(local(n,b2,p2)+local(m,b2,p2))%p2
            if sample is None:
                sample=(f,n,m,int(phi[m]-phi[n]),b,p,int(v[n]),int(v[m]),b2,p2,rem)
            if rem==0:
                second[G]+=1
                hits2.append((f,n,m))
    for G in Gs:
        if f in bands[G]:
            covered[G]+=1
    if k%1000==0:
        print("Processed",k,"/",len(work),"elapsed",round(time.monotonic()-start,1),
              flush=True)
print("Catalogues processed by band:",dict(covered))
print("First-prime collisions:",dict(first),"second-prime survivors:",dict(second))
print("Example (F desc,n,m,g,b,p,Phi_n(b),Phi_m(b),b2,p2,sum mod p2):",sample)
print("Candidates for exact division:",hits2)
```
