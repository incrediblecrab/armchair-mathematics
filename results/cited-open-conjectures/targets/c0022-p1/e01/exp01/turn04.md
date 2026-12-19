```python
from itertools import combinations
from math import comb, isqrt
from collections import Counter
from random import Random
import numpy as np
from sympy import factorint, divisors

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def gcd(a,b):
    while b:
        a,b = b,rem(a,b)
    return a

def divexact(a,b):
    v = 0
    while a.bit_length() >= b.bit_length():
        k = a.bit_length()-b.bit_length()
        v ^= 1<<k
        a ^= b<<k
    assert a == 0
    return v

def root_factor(n,m):
    f = (1<<n)|1
    for p in factorint(n):
        f = divexact(f,gcd(f,(1<<(n//p))|1))
    seen = set()
    for a in range(1,n):
        if f.bit_length()==m+1:
            break
        if a in seen:
            continue
        b,tr = a,0
        for _ in range(m):
            seen.add(b)
            tr ^= 1<<b
            b = 2*b%n
        h = gcd(f,tr)
        if h not in (1,f):
            f = min(h,divexact(f,h))
    assert f.bit_length()==m+1
    return f

def volume_lower(n,m):
    r,B = 0,1
    while B < (1<<m):
        r += 1
        B += comb(n,r)
    return 2*r+1

def trace_weights(n,bits,k):
    mask = (1<<n)-1
    rotations = [((bits<<j)&mask)|(bits>>(n-j)) for j in range(k)]
    z,W = 0,{0}
    for i in range(1,1<<k):
        z ^= rotations[(i&-i).bit_length()-1]
        W.add(z.bit_count())
    assert all(w%2==0 for w in W)
    return W

def revisit(n,m):
    f = root_factor(n,m)
    x,H = 1,[]
    for _ in range(n):
        H.append(x)
        x = rem(x<<1,f)
    assert x==1 and len(set(H))==n
    bits = sum((h&1)<<j for j,h in enumerate(H))
    k = min(17,m)
    W = trace_weights(n,bits,k)
    Lvol,Lspec = volume_lower(n,m),2*len(W)-1
    L = max(Lvol,Lspec)
    extras = range(m,n)
    rng = Random(n)
    best = n
    for s in (1,2,3,4,5,6):
        trials = (combinations(extras,s) if comb(len(extras),s)<=2_000_000 else
                  (rng.sample(extras,s) for _ in range(500_000)))
        for js in trials:
            residue,hi = 0,0
            for j in js:
                residue ^= H[j]
                hi ^= 1<<j
            word = hi|residue
            g = word.bit_count()
            if g%2:
                best = min(best,g)
                if g<L:
                    assert rem(word,f)==0 and residue.bit_length()<=m
                    print("EXCLUDED n,m =",n,m,"f =",hex(f),"extra powers =",tuple(js),
                          "odd word weight =",g,"volume lower =",Lvol,
                          "spectral lower =",Lspec,flush=True)
                    if g>=Lvol:
                        print("  spectral witness: rotations 0..%d, weights:"%(k-1),
                              sorted(W),flush=True)
                    return
    print("STILL UNRESOLVED",n,m,best,Lvol,Lspec,flush=True)

for n,m in [(47,23),(1823,911),(1831,305),(1879,939)]:
    revisit(n,m)

# Extend the exhaustive degree scan without field-sized log tables.
def mul(a,b,f,q):
    y = 0
    while b:
        if b&1: y ^= a
        b >>= 1
        a <<= 1
        if a&q: a ^= f
    return y

def power(a,e,f,q):
    z = 1
    while e:
        if e&1: z = mul(z,a,f,q)
        e >>= 1
        a = mul(a,a,f,q)
    return z

def primitive(m,primes):
    q = 1<<m
    return next(f for f in range(q+1,2*q,2)
                if power(2,q-1,f,q)==1 and
                all(power(2,(q-1)//p,f,q)!=1 for p in primes))

def geom(g,N,m,f):
    dtype = np.uint32 if m<=32 else np.uint64
    q = 1<<m
    H = np.empty(N,dtype=dtype)
    H[0] = 1
    s,a = 1,g
    while s<N:
        z = H[:min(s,N-s)]
        w = H[s:s+len(z)]
        w.fill(0)
        b = a
        for j in range(0,m,8):
            T = [0]
            for _ in range(8):
                T += [v^b for v in T]
                b <<= 1
                if b&q: b ^= f
            w ^= np.array(T,dtype=dtype)[(z>>j)&255]
        s *= 2
        a = mul(a,a,f,q)
    return H

def hitcount(S,Z):
    where = np.minimum(np.searchsorted(S,Z),len(S)-1)
    return int(np.count_nonzero(S[where]==Z))

def scan(m,n,f):
    q = 1<<m
    p = min(factorint(n))
    if p==3:
        return "odd triple from subgroup"
    if n==m+1:
        return "cube"
    g = power(2,(q-1)//n,f,q)
    N = min(n, max(8192,6*isqrt(q)))
    H = geom(g,N,m,f)
    S = np.sort(H)
    if hitcount(S,H^1):
        return "explicit odd triple"
    if N<n:
        if n>750_000:
            return "unresolved: partial H"
        H = geom(g,n,m,f)
        S = np.sort(H)
        if hitcount(S,H^1):
            return "explicit odd triple"
    assert len(S)==n and S[0]>0
    rng = Random(n)
    first = None
    for j in rng.sample(range(1,n),min(24,n-1)):
        z = H[j]^1
        c = hitcount(S,H^z)
        if first is None:
            first = c
        elif first != c:
            return "non-DR shell 2"

    # Express field elements in the first m powers of g, then exhibit an odd
    # zero sum. Every successful exit is a strict necessary-condition failure.
    basis = {}
    for j in range(m):
        v,w = int(H[j]),1<<j
        while v and (k:=v.bit_length()-1) in basis:
            a,b = basis[k]
            v,w = v^a,w^b
        assert v
        basis[v.bit_length()-1] = v,w
    def coords(v):
        w = 0
        while v:
            a,b = basis[v.bit_length()-1]
            v,w = v^a,w^b
        return w
    shortest = p
    for j in rng.sample(range(m,n),min(4096,n-m)):
        wt = 1+coords(int(H[j])).bit_count()
        if wt%2: shortest = min(shortest,wt)
    if shortest==3:
        return "explicit odd triple"
    if volume_lower(n,m)>shortest:
        return "odd relation vs volume"

    bits = int.from_bytes(np.packbits((H&1).astype(np.uint8),
                                      bitorder="little").tobytes(),"little")
    assert bits.bit_count()%2==0
    W = trace_weights(n,bits,min(10,m))
    if 2*len(W)-1>shortest:
        return "odd relation vs spectrum"
    return "unresolved: full H"

total = Counter()
remaining = []
for m in range(25,33):
    M = (1<<m)-1
    f = primitive(m,tuple(factorint(M)))
    ns = [int(n) for n in divisors(M) if n>1 and
          all(pow(2,m//p,int(n))!=1 for p in factorint(m))]
    counts = Counter()
    for n in ns:
        outcome = scan(m,n,f)
        counts[outcome] += 1
        if outcome.startswith("unresolved"):
            remaining.append((m,n,hex(f),outcome))
    total.update(counts)
    print("degree",m,"poly",hex(f),"parameters",len(ns),dict(counts),flush=True)
print("Degree 25..32 totals:",sum(total.values()),dict(total))
print("Unresolved:",remaining)
```
