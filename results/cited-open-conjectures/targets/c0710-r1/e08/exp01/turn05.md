```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, comb
import numpy as np

# Self-contained: no files or results from previous runs are required.
def square(x):
    x = F(x)
    return (x >= 0 and isqrt(x.numerator)**2 == x.numerator
            and isqrt(x.denominator)**2 == x.denominator)

@lru_cache(None)
def primes(n):
    n = abs(n)
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    return tuple(out + ([n] if n > 1 else []))

@lru_cache(None)
def classes(B):
    ds = [1]
    for p in primes(B):
        ds += [p*d for d in ds]
    return tuple(ds + [-d for d in ds])

@lru_cache(None)
def qr(m):
    return frozenset(i*i % m for i in range(m))

@lru_cache(None)
def local(d,A,b,p):
    # Necessary projective local condition on N^2=d*u^4+A*u^2*v^2+b*v^4.
    if p <= 7:
        m = {2:512,3:81,5:125,7:49}[p]
        squares = qr(m)
        return (any(((d*z+A)*z+b) % m in squares for z in squares)
                or any(((b*z+A)*z+d) % m in squares
                       for z in {i*i % m for i in range(0,m,p)}))
    for k,l,hs in ((d,b,range(p)),(b,d,(0,))):
        for h in hs:
            z = h*h
            f = (k*z+A)*z+l
            if f % p:
                if f % p in qr(p):
                    return True
            elif (2*h*(2*k*z+A)) % p or f % (p*p) == 0:
                return True
    return False

def upper(A,B,ps,limit):
    n = 0
    for d in classes(B):
        b = B//d
        if d < 0 and b < 0 and (A <= 0 or A*A < 4*B):
            continue
        if all(local(d,A,b,p) for p in ps):
            n += 1
            if n > limit:
                break
    return n

@lru_cache(None)
def rankzero(D,E):
    ps = sorted({2,*primes(D),*primes(E),*primes(E-D)})
    for e,f,g in ((0,D,E),(E,0,D),(D,0,E)):
        A,B = 2*e-f-g,(e-f)*(e-g)
        sides = sorted(((A,B),(-2*A,A*A-4*B)),key=lambda ab:len(classes(ab[1])))
        s = upper(*sides[0],ps,4)
        assert s
        if s <= 4:
            t = upper(*sides[1],ps,4//s)
            # Standard 2-isogeny formula: 4*2^rank = product of image orders.
            assert s*t >= 4
            if s*t == 4:
                return True
    return False

def dbl(x,D,E):
    return F((x*x-D*E)**2,4*x*(x-D)*(x-E))

def psi3(x,D,E):
    return ((3*x-4*(D+E))*x+6*D*E)*x*x-(D*E)**2

@lru_cache(None)
def slopes(a,b,c):
    # x=bc+abc*r puts the three square tests on y^2=x(x-D)(x-E).
    D,E,x0 = (b-a)*c,b*(c-a),b*c
    es = (0,D,E)
    z = dbl(x0,D,E)
    three = psi3(z,D,E) == 0
    if not (z in es or three or dbl(z,D,E) in es):
        return None
    if not rankzero(D,E):
        return None

    # Full rational 2-torsion: Mazur gives exponent 2,4,6 or 8.
    # x0 is not a 2-torsion abscissa. If its double has order 3,
    # that double and the 2-torsion generate all rational points.
    xs = set(map(F,es))
    if three:
        xs.add(z)
        for e in es:
            f,g = (v for v in es if v != e)
            xs.add(e+F((e-f)*(e-g),z-e))
    else:
        front = xs.copy()
        for _ in range(2):
            new = set()
            for x in front:
                ds = [x-e for e in es]
                if not all(map(square,ds)):
                    continue
                roots = [F(isqrt(v.numerator),isqrt(v.denominator)) for v in ds]
                for i,j,k in product((1,-1),repeat=3):
                    u,v,w = (i*roots[0],j*roots[1],k*roots[2])
                    new.add(x+u*v+v*w+w*u)
            front = new-xs
            xs |= new
    assert F(x0) in xs
    rs = [F(x-x0,a*b*c) for x in xs if x != x0]
    # A 57-window containing zero has at most 1+isqrt(56)=8 hits.
    return tuple(sorted(r for r in rs if
                        all(1+h*r > 0 and square(1+h*r) for h in (a,b,c))))

assert slopes(1,2,3) == ()
def normalized(s):
    a,b,c = (i-s[0] for i in s[1:])
    h = gcd(gcd(a,b),c)
    return a//h,b//h,c//h

def mirror(S):
    a,b,c = S
    return c-b,c-a,c

@lru_cache(None)
def blocks(n,k):
    return tuple(s for s in combinations(range(n),k)
                 if all(slopes(*normalized(v)) != () for v in combinations(s,4)))

for n in (11,12):
    print("compressed length",n,"five-subsets raw/remaining",comb(n,5),len(blocks(n,5)),
          "six-subsets raw/remaining",comb(n,6),len(blocks(n,6)),flush=True)

def mask(s):
    return sum(1 << i for i in s)

parts = []
for t in range(7):
    forced = mask((t,t+25,t+50))
    u,v = (tuple(range((t+k)%5,57,5)) for k in (-1,1))
    A,B = ([mask(w[i] for i in s) for s in blocks(len(w),5)] for w in (u,v))
    parts.append(np.array([forced|a|b for a in A for b in B],dtype=np.uint64))
print("independent compressed blocks only:",list(map(len,parts)),flush=True)

ms = np.concatenate(parts)
ix = [int.from_bytes(np.packbits((ms & np.uint64(1<<j))!=0,bitorder="little").tobytes(),
                     "little") for j in range(57)]
full = (1<<len(ms))-1
def counts(m):
    out = []
    for p in parts:
        out.append((m&((1<<len(p))-1)).bit_count())
        m >>= len(p)
    return out

pure,finite = {},{}
maxhit = nfinite = 0
for c in range(3,57):
    for a,b in combinations(range(1,c),2):
        if gcd(gcd(a,b),c) != 1:
            continue
        S = (a,b,c)
        rs = slopes(*S)
        if rs is None:
            continue
        killed = 0
        for h in range(1,56//c+1):
            for j in range(57-h*c):
                m = ix[j]&ix[j+h*a]&ix[j+h*b]&ix[j+h*c]
                if not m:
                    continue
                for R in rs:
                    if R <= 0:
                        continue
                    r = R/h
                    den = r.denominator
                    q = den*r.numerator
                    A = den*den-j*q
                    hits = [(i,isqrt(A+i*q)) for i in range(57)
                            if A+i*q >= 0 and isqrt(A+i*q)**2 == A+i*q]
                    maxhit = max(maxhit,len(hits))
                    nfinite += 1
                    if len(hits) >= 13:
                        print("CERTIFIED WIN N=57, a,q,hits:",A,q,hits,flush=True)
                        raise SystemExit
                killed |= m
        if killed:
            key = min(S,mirror(S))
            group = finite if rs else pure
            group[key] = group.get(key,0)|killed

def merge(values):
    out = 0
    for v in values:
        out |= v
    return out

live = full
for label,group in (("symmetric impossible quartets",{s:m for s,m in pure.items() if s==mirror(s)}),
                    ("all impossible quartets",pure),("finite-slope quartets",finite)):
    live &= ~merge(group.values())
    print(label,"shape orbits",len(group),"remaining by t",counts(live),
          "total",live.bit_count(),flush=True)
print("positive finite-slope placements:",nfinite,"maximum square count:",maxhit)

pool = {s:pure.get(s,0)|finite.get(s,0) for s in pure.keys()|finite.keys()}
remaining = full
selected = []
while remaining:
    s = min(pool,key=lambda k:(-(remaining&pool[k]).bit_count(),k))
    cut = (remaining&pool[s]).bit_count()
    if not cut:
        break
    remaining &= ~pool.pop(s)
    selected.append((s,cut))
print("greedy cover after compressed exclusions (shape, newly excluded):",selected)
print("uncovered by cover:",counts(remaining))
print("pure compressed shape orbits through span 11:",
      sorted({min((a,b,c),mirror((a,b,c))) for c in range(3,12)
              for a,b in combinations(range(1,c),2)
              if gcd(gcd(a,b),c)==1 and slopes(a,b,c)==()}))
```
