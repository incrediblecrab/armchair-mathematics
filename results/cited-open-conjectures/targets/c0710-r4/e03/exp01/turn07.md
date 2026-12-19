```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from math import prod
from collections import Counter
from time import monotonic
import numpy as np
from sympy import primerange

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
low = int("d020b092685408064c540140c0c10140000103601220a0944404a042942019402504101a20e008010400a090340b00c1100b0081c06107021006a02802c0800a01770a0410420848808400020100005c80e1054946104011740a04a00008182020a08880c026000c3910030002288310e406620408c110f0822002412400480c0205014000901266110a0009205c88d000022115c00600a590652207102083104011140242b08088c015303440510009108a08002a810402ac800001304402080000c40214280010f251803000074088a0c1bc341101",16)
assert low.bit_count()==387
primes = tuple(primerange(2,114))
seeds = {(0,11,14,17,32,47),(11,14,17,32,47,52),(0,1,4,14,17,32)}
known_masks = {0,1,2,4,8,15,16}
start = monotonic()

def pack(t):
    return sum(a<<(3*i) for i,a in enumerate(t))

def branch(e,i):
    a = e[i]
    return tuple(a-s if s!=a else prod(a-r for r in e if r!=a) for s in e)

@lru_cache(maxsize=131072)
def cls(p,n):
    assert n
    if not p:
        return int(n<0)
    v = 0
    while n%p==0:
        n //= p
        v ^= 1
    if p==2:
        return v | ((n%8 in (3,7))<<1) | ((n%8 in (3,5))<<2)
    return v | ((pow(n%p,(p-1)//2,p)!=1)<<1)

def all_masks(g):
    a = [0]
    for b in g:
        a += [v^b for v in a]
    return a

def allowed_bad(p,e,br,g):
    def loc(v):
        return pack(tuple(cls(p,a) for a in v))
    ids = all_masks([loc(v) for v in g])
    I = {0} | {loc(v) for v in br}
    def add(t):
        if not reduce(xor,t):
            I.add(pack(t))
    if not p:
        for a in e:
            add(tuple(int(a<s) for s in e))
    else:
        prec = 3 if p==2 else 1
        def vp(n):
            k = 0
            while n%p==0:
                n //= p
                k += 1
            return k
        bound = max(vp(s-r) for r,s in combinations(e,2))+prec
        units = [u for u in range(1,p**prec) if u%p]
        for k in range(bound):
            for z in {r+u*p**k for r in e for u in units}-set(e):
                add(tuple(cls(p,z-s) for s in e))
        for k in range(1,prec):
            for u in units:
                add(tuple(cls(p,p**k*(u-s*p**k)) for s in e))
    return {i for i in range(32) if ids[i] in I}

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def divmod_poly(a,b,p):
    a = trim([v%p for v in a])
    q = [0]*max(0,len(a)-len(b)+1)
    inv = pow(b[-1],-1,p)
    while len(a)>=len(b):
        d = len(a)-len(b)
        c = q[d] = a[-1]*inv%p
        for i,v in enumerate(b):
            a[d+i] = (a[d+i]-c*v)%p
        trim(a)
    return q,a

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def sub(a,b):
    return [(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]

def infinity_order(F,p,cap):
    # Polynomial continued fraction of sqrt(F), from highest x degree.
    # A convergent has constant norm exactly when the next complete
    # denominator is constant. Its numerator degree is then the pole order.
    h = [0]*4
    h[3] = 1
    for j in (2,1,0):
        h[j] = (F[j+3]-mul(h,h)[j+3])*pow(2,-1,p)%p
    P,Q = [],[1]
    n = 0
    while n<=cap:
        a,_ = divmod_poly(sub(h,[-v for v in P]),Q,p)
        n += len(a)-1
        if n>cap:
            break
        P = trim([v%p for v in sub(mul(a,Q),P)])
        Q,rem = divmod_poly(sub(F,mul(P,P)),Q,p)
        assert not rem and Q
        if len(Q)==1:
            return n
    return None

def tangent(S,p,cap=100):
    F = [1]
    for s in S:
        F = mul(F,[s,1])
    n = infinity_order(F,p,cap)
    if n is None:
        return None
    assert n>=3
    d,m = n-3,p*p
    U = [1]
    for k in range(1,2*n):
        U.append(((F[6-k] if k<=6 else 0)-sum(U[j]*U[k-j] for j in range(1,k)))*pow(2,-1,m)%m)
    M = np.array([[U[k+j+3] for j in range(d)]+[-U[k+n]%m]
                  for k in range(1,n-2)],dtype=np.int64).reshape(d,d+1)
    for j in range(d):
        piv = np.flatnonzero(M[j:,j]%p)
        assert len(piv)
        t = j+int(piv[0])
        if t!=j:
            M[[j,t]] = M[[t,j]]
        M[j,j:] = M[j,j:]*pow(int(M[j,j]),-1,m)%m
        c = M[:,j].copy()
        c[j] = 0
        M[:,j:] = (M[:,j:]-c[:,None]*M[j,j:])%m
    b = M[:,-1].tolist()+[1]
    c0,c1,h0,h1 = [sum(v*U[k+j+3] for j,v in enumerate(b))%m for k in range(n-2,n+2)]
    assert c0%p==c1%p==0 and h0%p
    B = c0//p*pow(h0,-1,p)%p
    A = (c1//p-B*h1)*pow(h0,-1,p)%p
    v = (A-sum(S)*pow(2,-1,p)*B)%p
    if not (B or v):
        return None
    return (v*pow(B,-1,p)%p if B else p),n

def certify(S):
    D = prod(s-S[0] for s in S[1:])
    e = tuple(-D//(s-S[0]) for s in S[1:])
    br = [branch(e,i) for i in range(5)]
    g = br[:4]+[tuple(-s for s in e)]
    remain = set(range(32))
    cert = []
    bad = [p for p in primes if p==2 or len({s%p for s in S})!=6]
    for p in [0]+bad:
        if remain==known_masks:
            break
        before = len(remain)
        remain &= allowed_bad(p,e,br,g)
        assert known_masks<=remain
        if len(remain)<before:
            cert.append((p,"local",before-len(remain)))
    for p in primes:
        if p in bad or p<7:
            continue
        sq = {a*a%p for a in range(p)}
        def loc(v):
            assert all(a%p for a in v)
            return sum((a%p not in sq)<<i for i,a in enumerate(v))
        ids = all_masks([loc(v) for v in g])
        known = [set() for _ in range(32)]
        known[0].add(-S[0]%p)
        known[loc(g[-1])].add(p)
        for i,b in enumerate(br):
            known[loc(b)].add(-S[i+1]%p)
        other = set()
        for x in range(p):
            F = prod(x+s for s in S)%p
            if F and F in sq:
                z = D*pow((x+S[0])%p,-1,p)%p
                other.add(loc(tuple(z-s for s in e)))
        options = [t for t in remain if ids[t] not in other]
        empty = {t for t in options if not known[ids[t]]}
        if empty:
            remain -= empty
            cert.append((p,"empty",len(empty)))
        options = [t for t in options if t not in empty]
        if options:
            T = tangent(S,p)
            if T is not None:
                z,n = T
                clean = {t for t in options if z not in known[ids[t]]}
                if clean:
                    remain -= clean
                    cert.append((p,(z,n),len(clean)))
        if not remain:
            break
    return remain,cert

assert tangent((0,11,14,17,32,47),13)==(0,11)
assert tangent((0,1,4,14,17,32),11)==(2,5)
done = flags = 0
hist = Counter()
unresolved = []
Fsets = []
allS = list(combinations(H,6))
order = sorted((i for i in range(len(allS)) if low>>i&1),key=lambda i:(allS[i] not in seeds,i))
for i in order:
    if monotonic()-start>252:
        break
    S = allS[i]
    rem,cert = certify(S)
    done |= 1<<i
    hist[len(rem)] += 1
    if not rem:
        flags |= 1<<i
        Fsets.append(set(S))
    elif len(unresolved)<18:
        unresolved.append((S,sorted(rem)))
    if S in seeds:
        print("seed",S,"remaining",sorted(rem),"steps",cert,flush=True)
print("processed",done.bit_count(),"complete: exactly branch points and infinities",flags.bit_count(),
      "histogram of unresolved mask counts",sorted(hist.items()))
print("first unresolved",unresolved)
print("complete bitset",hex(flags))
if done!=low:
    print("processed bitset",hex(done))
print("H subpatterns excluded by containment alone",
      [(k,sum(any(F.issubset(T) for F in Fsets) for T in combinations(H,k)))
       for k in range(6,14)])
```
