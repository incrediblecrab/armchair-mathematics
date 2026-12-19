```python
from math import gcd, isqrt, prod
from functools import reduce, lru_cache
from itertools import combinations
from sympy import factorint, primerange

# Full rational 2-descent, using (x-e0,x-e1) on y²=prod(x-e).
def piv(v, B):
    for k in sorted(B, reverse=True):
        if v >> k & 1:
            v ^= B[k]
    return v

def insert(v, B):
    r = piv(v, B)
    if r:
        B[r.bit_length()-1] = r
    return bool(r)

def kval(e, x):
    return tuple(x-a if x != a else prod(a-b for b in e if b != a) for a in e)

def valuation(a,p):
    k = 0
    while a % p == 0:
        k += 1
        a //= p
    return k,a

def local(a,p):
    k,v = valuation(a,p)
    if p == 2:
        # Odd units: sign and the character (2/v).
        return (k&1) | (int(v%4 == 3)<<1) | (int(v%8 in (3,5))<<2)
    return (k&1) | (int(pow(v%p,(p-1)//2,p) != 1)<<1)

@lru_cache(None)
def locbasis(e,p):
    w = 3 if p == 2 else 2
    B = {}
    def sample(vals):
        a,b,c = (local(z,p) for z in vals)
        if a^b^c == 0:
            insert(a | b<<w,B)
    for x in e:
        sample(kval(e,x))
    # Also sample x=n/4 at 2; 4 is a square in the Kummer coordinates.
    if p == 2:
        for x in (1,3,5,7):
            sample(tuple(x-4*a for a in e))
    depth = max(valuation(a-b,p)[0] for a,b in combinations(e,2))+4
    for v in range(depth+1):
        for a in e:
            for h in range(1,8 if p == 2 else p):
                if h%p:
                    sample(kval(e,a+h*p**v))
                    if len(B) == w:
                        return B
    assert len(B)==w, (e,p,B)
    return B

@lru_cache(None)
def descent(e):
    bad = sorted({2} | {int(p) for a,b in combinations(e,2) for p in factorint(abs(a-b))})
    G = [-1]+bad
    columns = [int(i==0 and a==-1) for i in range(2) for a in G]
    off = 1  # At the real place x-e0 is nonnegative.
    for p in bad:
        w = 3 if p==2 else 2
        B = locbasis(e,p)
        for i in range(2):
            for j,a in enumerate(G):
                columns[i*len(G)+j] |= piv(local(a,p)<<(i*w), B) << off
        off += 2*w
    C = {}
    for c in columns:
        insert(c,C)
    return bad, len(columns)-len(C)  # 2-Selmer dimension

@lru_cache(None)
def squareclass(n):
    return frozenset(([-1] if n<0 else []) +
                     [int(p) for p,v in factorint(abs(n)).items() if v%2])

def global_vec(e,x,G):
    z = 0
    for i,a in enumerate(kval(e,x)[:2]):
        for p in squareclass(a):
            z ^= 1<<(i*len(G)+G.index(p))
    return z

def tors_bound(e):
    b = 0
    cert = []
    for p0 in primerange(3,120):
        p = int(p0)
        if len(set(a%p for a in e)) != 3: continue
        residues = {j*j%p for j in range(p)}
        n = 1
        for x in range(p):
            y2 = prod(x-a for a in e)%p
            n += 1 if y2==0 else 2*int(y2 in residues)
        c = gcd(b,n)
        if c != b: cert.append((p,n))
        b = c
    return b,cert

for e in [(0,32,35),(0,28,30)]:
    bad,sel = descent(e)
    G = [-1]+bad
    B = {}
    for x in e: insert(global_vec(e,x,G),B)
    ts = tors_bound(e)
    print("roots",e,"bad",bad,"Selmer dimension",sel,"torsion bound and primes",ts,
          "dimension from 2-torsion",len(B))
    gens = []
    for x in range(0,100001):
        z = prod(x-a for a in e)
        if z>0 and isqrt(z)**2==z and insert(global_vec(e,x,G),B):
            gens.append((x,isqrt(z)))
    print("independent integral points mod 2 and listed torsion:",gens,
          "dimension attained",len(B),"rank upper bound",sel-2)
```

