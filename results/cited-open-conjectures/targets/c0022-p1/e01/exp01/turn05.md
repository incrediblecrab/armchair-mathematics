```python
from collections import Counter
from itertools import combinations
from math import comb
from random import Random
import numpy as np
from sympy import divisors, factorint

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
        j = a.bit_length()-b.bit_length()
        v ^= 1<<j
        a ^= b<<j
    assert a == 0
    return v

def mul(a,b,f,q):
    y = 0
    while b:
        if b&1: y ^= a
        b >>= 1
        a <<= 1
        if a&q: a ^= f
    return y

def pw(a,e,f,q):
    v = 1
    while e:
        if e&1: v = mul(v,a,f,q)
        a = mul(a,a,f,q)
        e >>= 1
    return v

def weights(n,bits,js,W):
    mask = (1<<n)-1
    directions = [((bits<<j)&mask)|(bits>>(n-j)) for j in js]
    v = 0
    for i in range(1,1<<len(js)):
        v ^= directions[(i&-i).bit_length()-1]
        W.add(v.bit_count())
    assert all(w%2==0 for w in W)

def close1831():
    n,m = 1831,305
    # n is prime; start with (X^n+1)/(X+1) and split by traces.
    f = (1<<n)-1
    assert list(factorint(n))==[n]
    seen = set()
    for a in range(1,n):
        if f.bit_length()==m+1: break
        if a in seen: continue
        b,tr = a,0
        for _ in range(m):
            seen.add(b)
            tr ^= 1<<b
            b = 2*b%n
        h = gcd(f,tr)
        if h not in (1,f):
            f = min(h,divexact(f,h))
    assert f.bit_length()==m+1
    H,x = [],1
    for _ in range(n):
        H.append(x)
        x = rem(x<<1,f)
    assert x==1 and len(set(H))==n
    bits = sum((h&1)<<j for j,h in enumerate(H))
    W,rng = {0},Random(n)
    used = []
    for t in range(12):
        js = list(range(17)) if t==0 else rng.sample(range(n),17)
        used.append(js)
        weights(n,bits,js,W)
        if 2*len(W)-1 >= 123: break
    L = 2*len(W)-1
    print("1831 spectral lower",L,"distinct weights",sorted(W),flush=True)
    rng = Random(n)
    extras = range(m,n)
    for s in range(1,7):
        trials = (combinations(extras,s) if comb(len(extras),s)<=2_000_000 else
                  (rng.sample(extras,s) for _ in range(500_000)))
        for js in trials:
            residue,hi = 0,0
            for j in js:
                residue ^= H[j]
                hi ^= 1<<j
            word = hi|residue
            g = word.bit_count()
            if g%2 and g<L:
                assert rem(word,f)==0
                print("1831 EXCLUDED: f",hex(f),"extra powers",tuple(js),
                      "odd relation weight",g,"spectral lower",L,
                      "rotation sets",used,flush=True)
                return
    print("1831: no new joint witness",flush=True)

def geom(g,N,m,f):
    q = 1<<m
    dtype = np.uint32 if m<=32 else np.uint64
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

def hitcount(S,H,z):
    result = 0
    for a in range(0,len(H),1<<17):
        X = H[a:a+(1<<17)] ^ z
        where = np.minimum(np.searchsorted(S,X),len(S)-1)
        result += int(np.count_nonzero(S[where]==X))
    return result

def close_dense(m,n,f):
    q = 1<<m
    for s in divisors(n):
        if not 3<=s<=1023: continue
        B = set(map(int,geom(pw(2,(q-1)//int(s),f,q),int(s),m,f)))
        for h in B:
            if (h^1) in B:
                print("EXCLUDED if d>=5:",m,n,hex(f),"odd triple in subgroup",s,
                      "field masks",hex(1),hex(h),hex(h^1),flush=True)
                return
    H = geom(pw(2,(q-1)//n,f,q),n,m,f)
    S = np.sort(H)
    first = None
    for j in [n//min(factorint(n)),1,2,3,*Random(n).sample(range(1,n),32)]:
        z = 1 ^ int(H[j])
        c = hitcount(S,H,z)
        assert c>=2
        if first is None: first = (z,c)
        if c!=first[1]:
            print("EXCLUDED non-DR:",m,n,hex(f),
                  "shell-2 (field mask,c) witnesses",(hex(first[0]),first[1]),(hex(z),c),
                  flush=True)
            return
    print("UNRESOLVED dense:",m,n,flush=True)

for m,n,f in [(28,2080895,0x10000009),(32,1114129,0x1000000af),
              (32,5570645,0x1000000af)]:
    close_dense(m,n,f)
close1831()

# Additional sparse parameters of higher extension degree.
def primitive(m,primes):
    q = 1<<m
    return next(f for f in range(q+1,2*q,2) if f.bit_count()%2
                and pw(2,q-1,f,q)==1 and
                all(pw(2,(q-1)//p,f,q)!=1 for p in primes))

def sparse(m,n,f):
    if n==m+1: return "cube"
    if n%3==0 or n%7==0: return "subfield odd triple"
    q = 1<<m
    H = geom(pw(2,(q-1)//n,f,q),n,m,f)
    S = np.sort(H)
    if hitcount(S,H,1): return "odd triple"
    rng = Random(n)
    C = set()
    for j in [n//min(factorint(n)),*rng.sample(range(1,n),min(10,n-1))]:
        C.add(hitcount(S,H,1^int(H[j])))
        if len(C)>1: return "non-DR shell 2"

    r,B = 0,1
    while B<q:
        r += 1
        B += comb(n,r)
    L = 2*r+1
    g = min(factorint(n))
    if L>g: return "odd relation vs volume"
    bits = int.from_bytes(np.packbits((H&1).astype(np.uint8),
                                       bitorder="little").tobytes(),"little")
    W = {0}
    for js in [list(range(10)),rng.sample(range(n),12)]:
        weights(n,bits,js,W)
        L = max(L,2*len(W)-1)
        if L>g: return "odd relation vs spectral/volume lower"

    basis = {}
    for j in range(m):
        v,w = int(H[j]),1<<j
        while v and (k:=v.bit_length()-1) in basis:
            a,b = basis[k]
            v,w = v^a,w^b
        assert v
        basis[v.bit_length()-1] = v,w
    rs = []
    for j in rng.sample(range(m,n),min(n-m,4096)):
        v,w = int(H[j]),0
        while v:
            a,b = basis[v.bit_length()-1]
            v,w = v^a,w^b
        rs.append(w)
        k = 1+w.bit_count()
        if k%2 and k<L: return "odd relation vs spectral/volume lower"
    for a,b in combinations(rs[:192],2):
        k = 2+(a^b).bit_count()
        if k%2 and k<L: return "odd relation vs spectral/volume lower"
    return "unresolved"

total,left,cubes = Counter(),[],[]
for m in range(33,65):
    M = (1<<m)-1
    ns = [int(n) for n in divisors(M) if 1<n<=65535 and
          all(pow(2,m//p,int(n))!=1 for p in factorint(m))]
    f = primitive(m,tuple(factorint(M))) if ns else None
    for n in ns:
        status = sparse(m,n,f)
        total[status] += 1
        if status=="unresolved": left.append((m,n))
        if status=="cube": cubes.append((m,n))
print("Exhaustive 33<=ord<=64, n<=65535:",sum(total.values()),dict(total))
print("Cubes:",cubes,"unresolved:",left)
```
