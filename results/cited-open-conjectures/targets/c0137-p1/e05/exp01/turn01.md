```python
from fractions import Fraction as Q
from itertools import product
from math import gcd
from collections import Counter
import numpy as np
import sympy as s
import time

start = time.monotonic()
N = 100000
Gs = (32, 64, 128, 256, 512)
x = s.Symbol("x")

# Certified inner radius: for u <= 3/5,
# 1/sqrt(1-u^2)-1 <= 25*u^2/36. Hence sum_j asin((3/5)^j)
# <= 3/2 + (25/108)*(27/98) < pi/2. Every Phi_n has positive
# real part on this disk, by the Mobius product with factors 1-z^d.
L = Q(3, 5)
assert Q(3, 2) + Q(25, 108)*Q(27, 98) < Q(157, 100)

def outer(G):
    def excludes(k):
        r = Q(k, 100)
        q = 1/r
        tail = 1 - q**81/(1-q)
        if tail <= 0:
            return False
        # prod_{j>80}(1-q^j) >= 1-sum_{j>80}q^j.
        u = q
        for j in range(1, 81):
            tail *= 1-u
            u *= q
        return r**G * tail**2 > 1
    a, b = 100, 400
    assert excludes(b)
    while b-a > 1:
        k = (a+b)//2
        if excludes(k):
            b = k
        else:
            a = k
    return Q(b, 100)

U = {G: outer(G) for G in Gs}
print("Strict outer radii:", {G: str(u) for G,u in U.items()}, flush=True)

def inside(f, r):
    # Schur recursion on f(r*x), coefficients in descending order.
    n = len(f)-1
    a, b = r.numerator, r.denominator
    h = [v*a**(n-i)*b**i for i,v in enumerate(f)]
    while len(h)>1:
        A, B = h[0], h[-1]
        if abs(B) >= abs(A):
            return False
        t = [A*h[i]-B*h[-1-i] for i in range(len(h)-1)]
        k = gcd(*t)
        h = [v//k for v in t]
    return True

def candidates(u):
    # Three conjugate-pair moduli r_i with product 1. The maximum
    # of each power sum bound 2*sum r_i^k is attained at a vertex
    # of the polygon in (log r_1,log r_2,log r_3).
    vertices = [(v,w,1/(v*w)) for v,w in product((L,u),repeat=2)
                if L <= 1/(v*w) <= u]
    def bound(k):
        return int(max(2*sum(t**k for t in V) for V in vertices))
    A,B,C = map(bound,(1,2,3))
    E,D,H = map(bound,(-1,-2,-3))
    out = []
    for a in range(-A,A+1):
        for e in range(-E,E+1):
            for b in range((a*a-B+1)//2, (a*a+B)//2+1):
                for d in range((e*e-D+1)//2, (e*e+D)//2+1):
                    if (a,b)==(e,d):
                        continue
                    v, w = -a**3+3*a*b, -e**3+3*e*d
                    lo = max((v-C+2)//3,(w-H+2)//3)
                    hi = min((v+C)//3,(w+H)//3)
                    for c in range(lo,hi+1):
                        if 2+b+d <= abs(a+c+e):
                            continue  # F(1) and F(-1) must both be positive
                        f = (1,a,b,c,d,e,1)
                        if not inside(f,u) or not inside(f[::-1],1/L):
                            continue
                        P = s.Poly.from_list(f,x,domain=s.ZZ)
                        if P.count_roots(-s.oo,s.oo)==0 and P.is_irreducible:
                            out.append(f)
    return sorted(out)

catalog = candidates(U[32])
bands = {G: {f for f in catalog if inside(f,U[G])} for G in Gs}
print("Irreducible nonreciprocal totally complex sextics in certified annuli:",
      {G:len(v) for G,v in bands.items()}, flush=True)

phi = np.arange(N+1,dtype=np.int64)
large_i, large_j, small = [], [], []
for p in map(int,s.primerange(2,N+1)):
    phi[p::p] -= phi[p::p]//p
    if p*p<=N:
        small.append(p)
    else:
        large_i.extend(range(p,N+1,p))
        large_j.extend(range(1,N//p+1))
I,J = np.array(large_i),np.array(large_j)
cnt = np.bincount(phi[3:],minlength=N+1)
upper = {G:min(664,2*G-2) for G in Gs}
print("Unordered pairs per band:",
      {G:sum(int(cnt[g:] @ cnt[:-g]) for g in range(G,upper[G]+1,2)) for G in Gs},
      flush=True)

def inverses(a,p):
    layers = []
    while len(a)>1:
        layers.append(a)
        if len(a)%2:
            a=np.append(a,1)
        a=(a[::2]*a[1::2])%p
    z=np.array([pow(int(a[0]),-1,p)],dtype=np.int64)
    for a in reversed(layers):
        n=len(a)
        if n%2:
            a=np.append(a,1)
        y=np.empty(len(a),dtype=np.int64)
        y[::2]=(z*a[1::2])%p
        y[1::2]=(z*a[::2])%p
        z=y[:n]
    return z

def values(b,p):
    B=320
    a=np.array([pow(b,i,p) for i in range(B)],dtype=np.int64)
    c=np.array([pow(b,i*B,p) for i in range(N//B+1)],dtype=np.int64)
    num=((c[:,None]*a)%p).ravel()[:N+1]-1
    assert np.all(num[1:]!=0)
    den=np.ones(N+1,dtype=np.int64)
    for q in small:
        t=slice(1,N//q+1)
        y=(den[q::q]*num[t])%p
        num[q::q]=(num[q::q]*den[t])%p
        den[q::q]=y
    y=(den[I]*num[J])%p
    num[I]=(num[I]*den[J])%p
    den[I]=y
    return (num*inverses(den,p))%p

def witnesses(f):
    for p in s.primerange(10**9,10**9+10000):
        P=s.Poly.from_list(f,x,modulus=p)
        for b in sorted(int(z)%p for z in P.ground_roots()):
            if int(s.n_order(b,p))>N:
                yield b,p
                break

def local_value(n,b,p):
    v=1
    for d in s.divisors(n):
        mu=int(s.mobius(n//d))
        if mu:
            v=v*pow((pow(b,int(d),p)-1)%p,mu,p)%p
    return v

first, second = Counter(), Counter()
sample = None
confirmed_mod = []
for k,f in enumerate(catalog,1):
    W=witnesses(f)
    b,p=next(W)
    v=values(b,p)
    if k==1:
        for n in (3,6,9,30,225,9973,65536,99999,100000):
            assert v[n]==local_value(n,b,p)
    order=np.argsort(v[3:],kind="stable")+3
    vals=v[order]
    target=p-vals
    ix=np.searchsorted(vals,target)
    active=np.flatnonzero(vals[np.minimum(ix,len(vals)-1)]==target)
    hits=[]
    for i in active:
        n=int(order[i])
        for j in range(ix[i],np.searchsorted(vals,target[i],side="right")):
            m=int(order[j])
            if n>=m:
                continue
            g=abs(int(phi[n])-int(phi[m]))
            G=1<<(g.bit_length()-1) if g else 0
            if G in bands and g<=upper[G] and f in bands[G]:
                first[G]+=1
                hits.append((G,n,m))
    if hits:
        b2,p2=next(W)
        for G,n,m in hits:
            rem=(local_value(n,b2,p2)+local_value(m,b2,p2))%p2
            if sample is None:
                sample=(f,n,m,G,b,p,int(v[n]),int(v[m]),b2,p2,rem)
            if rem==0:
                second[G]+=1
                confirmed_mod.append((f,n,m))
    if k%100==0:
        print("Processed",k,"of",len(catalog),"elapsed",round(time.monotonic()-start,1),flush=True)
print("First-prime collisions:",dict(first),"second-prime survivors:",dict(second))
print("Example (F desc,n,m,G,b,p,Phi_n(b),Phi_m(b),b2,p2,sum mod p2):",sample)
print("Candidates for exact division:",confirmed_mod)
```
