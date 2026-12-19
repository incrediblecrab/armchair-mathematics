```python
from itertools import combinations
from math import gcd, isqrt, prod
from collections import Counter
from sympy import factorint

# Split 2-descent on y^2=prod(X-r). A global Kummer class has five
# coordinates with square product, supported on -1 and the bad primes.
# Impose membership in a local image only after actually spanning it.
def insert(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return True
        x ^= B[k]
    return False

def reduce_by(B, x):
    for k in sorted(B, reverse=True):
        if (x >> k) & 1:
            x ^= B[k]
    return x

def symbol(z, p):
    assert z
    if p == 0:
        return int(z < 0)
    v = 0
    while z % p == 0:
        z //= p
        v ^= 1
    if p == 2:
        u = z % 8
        return v | (int(u in (3,7)) << 1) | (int(u in (3,5)) << 2)
    return v | (int(pow(z % p, (p-1)//2, p) != 1) << 1)

def local_basis(R, p):
    width, target = (1,2) if p == 0 else (3,6) if p == 2 else (2,4)
    B, witness = {}, []
    def add(vals, tag):
        bits = [symbol(z,p) for z in vals]
        parity = 0
        for b in bits:
            parity ^= b
        if parity == 0:
            packed = sum(b << (width*j) for j,b in enumerate(bits))
            if insert(B, packed):
                witness.append(tag)
    for j,r in enumerate(R):
        vals = [r-t if t != r else prod(r-u for u in R if u != r) for t in R]
        add(vals, ("branch", j))
    def samples():
        for x in range(-32,33):
            yield x,1
        if not p:
            for a,b in zip(sorted(R),sorted(R)[1:]):
                yield a+b,2
            return
        for d in (p,p*p,p**4):
            for n in range(-16,17):
                if n % p:
                    yield n,d
        for e in range(10):
            for r in R:
                for u in range(1,max(17,2*p+1)):
                    if u%p:
                        yield r+u*p**e,1
                        yield r-u*p**e,1
    for n,d in samples():
        if len(B) >= target:
            break
        if all(n != d*r for r in R):
            add([(n-d*r)*d for r in R], ("x",n,d))
    assert len(B) <= target
    return width,target,B,witness

def descent(R):
    bad = sorted({2} | {int(p) for r,s in combinations(R,2) for p in factorint(abs(r-s))})
    G = [(z,j) for z in [-1]+bad for j in range(4)]
    eqs = {}
    print("roots:",R,"bad primes:",bad,"global dimension:",len(G))
    for p in [0]+bad:
        w,t,B,wit = local_basis(R,p)
        if len(B) < t:
            print("incomplete local image; NOT imposing it:",p,len(B),t,wit)
            continue
        cols = []
        for z,j in G:
            b = symbol(z,p)
            cols.append(reduce_by(B, (b << (w*j)) | (b << (4*w))))
        old = len(eqs)
        for k in range(5*w):
            insert(eqs,sum(((c>>k)&1)<<i for i,c in enumerate(cols)))
        print("place", p or "real", "local generators",wit,
              "new independent constraints",len(eqs)-old)
    print("global classes dimension bound, rational 2-torsion dimension, rank bound:",
          len(G)-len(eqs),4,len(G)-len(eqs)-4)

descent((-2640,-792,-720,660,990))
descent((-20,-28,-70,420,210))

# Test the actual integer progressions from Remark 9, with one common
# intercept and step for all 14 tests; do not merge square classes.
M = (0,5,7,12,16,21,25,40,51,52,55,57,62,69)
pairs = set()
for b,c,d,e in combinations(M,4):
    u,v,z = c-b,d-b,e-b
    a = ((u+v-z)**2-4*u*v)**2
    q = 8*(u+v-z)*(u-v-z)*(u-v+z)
    if q:
        square_factor = prod(int(p)**(2*(int(vp)//2)) for p,vp in factorint(gcd(a,abs(q))).items())
        pairs.add((q//square_factor,(a-b*q)//square_factor))
hist, best = Counter(), []
for q,a in sorted(pairs):
    hits = [(i,isqrt(a+q*i)) for i in M if a+q*i >= 0 and isqrt(a+q*i)**2 == a+q*i]
    hist[len(hits)] += 1
    if not best or len(hits)>len(best[0][2]):
        best = [(q,a,hits)]
    elif len(hits)==len(best[0][2]):
        best.append((q,a,hits))
print("actual normalized (q,a) pairs:",len(pairs),"hit histogram:",sorted(hist.items()),"best:",best)
```
