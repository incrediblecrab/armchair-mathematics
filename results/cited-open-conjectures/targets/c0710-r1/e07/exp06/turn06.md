```python
from math import gcd, isqrt, lcm, prod
from itertools import combinations
from functools import lru_cache
from collections import Counter
from sympy import factorint, primerange

# Use the surviving coefficient classes to test 13-hit extensions, not just
# individual block realizations. All primes used here have good reduction.
M = lcm(*range(1,161))
block = (0,1,3,7,8)
offsets = set(range(-48,57))
windows = [set(range(s,s+57)) for s in range(-48,1)]
def order(p):
    x,y = 24%p,168%p
    h,k = x,y
    for n in range(1,2*p+5):
        if h==x and (k+y)%p==0: return n+1
        m = ((3*h*h+58*h-96)*pow(2*k,-1,p) if h==x else
             (y-k)*pow(x-h,-1,p))%p
        z = (m*m-29-h-x)%p
        h,k = z,(m*(h-z)-k)%p
    raise AssertionError(p)

rules = {}
for p in map(int,primerange(11,800)):
    o = order(p)
    if M%o==0:
        rules[p,o] = {j for j in offsets if pow((1+120*j)%p,(p-1)//2,p)!=p-1}
H = offsets.copy()
cert = []
while max(len(H&w) for w in windows)>12:
    key = min(rules, key=lambda a:(max(len(H&rules[a]&w) for w in windows),
                                   len(H&rules[a]),a))
    K = H & rules.pop(key)
    assert K!=H
    H=K
    cert.append((*key,max(len(H&w) for w in windows)))
assert set(block)<=H
print("class +/-5 eliminated for 13 hits: (prime, ord(P), maximum still possible)",cert)
print("remaining offsets for this certificate:",sorted(H))
print("for +/-1 every good p with ord_p(P)|M divides the reduced slope numerator")

# For the surviving +/-1 classes the slope is 0 mod these same primes.
# A sixth hit k forces a rational point near t=0 on the genus-two curve
# y²=(1+t)(1+3t)(1+7t)(1+8t)(1+kt). Find rank <=1 cases for a
# residue-disk Chabauty test; rank alone does not exclude any sixth hit.
def reduce2(a,B):
    for j in sorted(B,reverse=True):
        if (a>>j)&1: a ^= B[j]
    return a
def put(a,B):
    a=reduce2(a,B)
    if a: B[a.bit_length()-1]=a
def val(a,p):
    k=0
    while a%p==0:
        a//=p
        k+=1
    return k,a
def local(a,p):
    v,u=val(a,p)
    if p==2: return (v&1)|((u%4==3)<<1)|((u%8 in (3,5))<<2)
    return (v&1)|((pow(u%p,(p-1)//2,p)!=1)<<1)
def branch(e,x):
    return [x-a if x!=a else prod(x-z for z in e if z!=x) for a in e]
def pack(z,w): return sum(a<<(w*j) for j,a in enumerate(z[:4]))
@lru_cache(None)
def primes_of(n): return tuple(map(int,factorint(n)))
def model(k):
    V=(1,3,7,8,k)
    c=prod(V)
    e=sorted(-c//v for v in V)
    d=gcd(*(a-e[0] for a in e[1:]))
    h=prod(int(p)**(int(i)//2) for p,i in factorint(d).items())
    return tuple((a-e[0])//(h*h) for a in e)
def rank_bound(e):
    bad=sorted({2}|{p for a,b in combinations(e,2) for p in primes_of(b-a)})
    G=[-1]+bad
    cols=[0]*(4*len(G))
    shift=0
    missed=[]
    for p in [0]+bad:
        w=1 if p==0 else 3 if p==2 else 2
        dim=2 if p==0 else 6 if p==2 else 4
        B={}
        loc=(lambda z:int(z<0)) if p==0 else (lambda z:local(z,p))
        def sample(z):
            v=list(map(loc,z))
            if v[0]^v[1]^v[2]^v[3]^v[4]==0: put(pack(v,w),B)
        for a in e: sample(branch(e,a))
        if p==2:
            for a in (1,3,5,7): sample([a-4*b for b in e])
        if p and len(B)<dim:
            depth=max(val(b-a,p)[0] for a,b in combinations(e,2))+4
            for i in range(depth+1):
                if len(B)==dim: break
                for a in e:
                    for j in range(1,8 if p==2 else p):
                        if j%p: sample(branch(e,a+j*p**i))
                    if len(B)==dim: break
        assert len(B)<=dim
        if len(B)!=dim:
            missed.append(p)
            continue  # Omitting a local condition is safe for an upper bound.
        for i in range(4):
            for j,a in enumerate(G):
                cols[i*len(G)+j] |= reduce2(loc(a)<<(i*w),B)<<shift
        shift+=4*w
    C={}
    for v in cols: put(v,C)
    return len(cols)-len(C)-4,missed

bounds={}
missing=Counter()
for k in sorted(offsets-set(block)):
    r,skip=rank_bound(model(k))
    bounds[k]=r
    missing.update(skip)
print("sixth-offset Jacobian rank upper bounds:",sorted(Counter(bounds.values()).items()))
print("offsets of rank bound <=1:",[k for k,r in bounds.items() if r<=1])
print("skipped local places (weaker safe bounds):",sorted(missing.items()))
```
