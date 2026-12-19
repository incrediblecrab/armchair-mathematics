```python
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from math import gcd, prod, isqrt, comb
from time import monotonic
from base64 import b85encode
from sympy import factorint, primerange, Poly, symbols

start = monotonic()
def insert(b, x):
    while x:
        k = x.bit_length()-1
        if k not in b:
            b[k] = x
            return
        x ^= b[k]

@lru_cache(None)
def primes(n):
    return tuple(map(int, factorint(abs(n))))

def val(n,p):
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k

@lru_cache(maxsize=250000)
def loc(n,p):
    assert n
    if not p:
        return int(n < 0)
    k = val(n,p)
    u = n//p**k
    if p == 2:
        return (k&1) | ({1:0,7:1,5:2,3:3}[u%8]<<1)
    return (k&1) | (int(pow(u%p,(p-1)//2,p)!=1)<<1)

def image(b,c,p):
    r = (0,b,c)
    d = 1 if not p else 3 if p==2 else 2
    basis = {}
    for i,t in enumerate(r):
        f = [t-v for v in r]
        f[i] = prod(z for z in f if z)
        insert(basis, loc(f[0],p) | loc(f[1],p)<<d)
    if p and len(basis)<d:
        for den in ([1,4,16] if p==2 else [1]):
            if len(basis)==d: break
            depth = max(val(den*z,p) for z in (b,c,c-b))
            for k in range(depth+4):
                if len(basis)==d: break
                for t in r:
                    if len(basis)==d: break
                    for u in range(1,9 if p==2 else p):
                        if not u%p: continue
                        x = den*t+u*p**k
                        f = (x,x-den*b,x-den*c)
                        if 0 in f: continue
                        a,h,j = (loc(z,p) for z in f)
                        if a^h^j == 0:
                            insert(basis,a | h<<d)
                            if len(basis)==d: break
    # If incomplete, omit this place entirely; this only weakens the bound.
    return d, (tuple(basis.values()) if len(basis)==d else None)

@lru_cache(None)
def annihilators(d,span):
    return tuple(h for h in range(1,1<<(2*d))
                 if not any((h&v).bit_count()&1 for v in span))

@lru_cache(None)
def descent(b,c):
    ps = sorted({2}.union(primes(b),primes(c),primes(c-b)))
    gen = [-1]+ps
    n = len(gen)
    basis = {}
    trace = []
    for p in [0]+ps:
        d,span = image(b,c,p)
        if span is not None:
            cols = [loc(z,p) for z in gen]
            cols += [z<<d for z in cols]
            for h in annihilators(d,tuple(sorted(span))):
                insert(basis,sum(((h&z).bit_count()&1)<<j for j,z in enumerate(cols)))
        trace.append(len(basis))
    return 2*n-len(basis)-2, (2*n,tuple([0]+ps),tuple(trace))

good_primes = list(map(int,primerange(3,260)))
@lru_cache(None)
def mod_count(p,b,c):
    return 1+sum(1 if not (v:=x*(x-b)*(x-c)%p) else
                 2*int(pow(v,(p-1)//2,p)==1) for x in range(p))

@lru_cache(None)
def tors(b,c):
    g=0
    witness=[]
    for p in good_primes:
        if b*c*(b-c)%p==0: continue
        n=mod_count(p,b%p,c%p)
        h=gcd(g,n)
        if h!=g: witness.append((p,n))
        g=h
        if g==4: break
    return g,tuple(witness)

T=symbols('T')
@lru_cache(None)
def quotient(b,c):
    rk,tr=descent(b,c)
    if rk: return None
    g,wit=tors(b,c)
    # Compatible points belong to 2E(Q): each of their three root
    # differences is a square. Thus their orders divide g/4.
    if g not in (4,8,12,16): return None
    xs = {F(0),F(b),F(c)}
    if g==12:
        psi=Poly(3*T**4-4*(b+c)*T**3+6*b*c*T**2-b*b*c*c,T)
        xs.update(F(int(z.p),int(z.q)) for z in psi.ground_roots())
    if g==16:
        # A nonidentity 2-torsion point which is a double must be
        # the largest real root. The x-coordinates of its halves follow.
        h=c*(c-b)
        if isqrt(h)**2==h:
            xs.update((F(c-isqrt(h)),F(c+isqrt(h))))
    return tuple(sorted(xs)),tr,wit

def sqrt_rat(x):
    x=F(x)
    if x<0: return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None

@lru_cache(None)
def square_scale(n):
    return prod(p**(2*(val(n,p)//2)) for p in primes(n))

def finite_ratios(w,i,j,reciprocal):
    r=((w-2*j)**2,(w-2*i)**2,w*w)
    C=prod(r)
    rr=sorted(-C//z for z in r) if reciprocal else r
    b,c=rr[1]-rr[0],rr[2]-rr[0]
    scale=square_scale(gcd(b,c))
    result=quotient(b//scale,c//scale)
    if result is None: return None
    xs,tr,wit=result
    out=set()
    for z in xs:
        X=rr[0]+scale*z
        if reciprocal and X==0: continue
        U=-F(C,X) if reciprocal else X
        if U<=w*w: continue
        root=sqrt_rat(U)
        if root is None or any(sqrt_rat(U-h) is None for h in r): continue
        x=(root-w)/2
        if all(sqrt_rat(x*(x+s)) is not None for s in (i,j,w-j,w-i,w)):
            out.add(x)
    return tuple(sorted(out)),tr,wit

def hits(x):
    a,d=x.numerator,x.denominator
    return tuple(k for k in range(53) if isqrt(a*(a+k*d))**2==a*(a+k*d))

print("Benchmark",hits(F(1,24)),flush=True)
mirror=[]
for i in range(2,26):
    for reciprocal in (False,True):
        z=finite_ratios(52,1,i,reciprocal)
        if z is not None:
            xs,tr,wit=z
            print("mirror",i,"reciprocal" if reciprocal else "direct",
                  "complete positive a/q",tuple(map(str,xs)),tr,wit,flush=True)
            if all(len(hits(x))<13 for x in xs): mirror.append(i)
            break
m=len(mirror)
print("Mirror exclusions",mirror,"sets remaining",
      sum(comb(m,h)*2**h*comb(49-2*m,9-h) for h in range(min(m,9)+1)),
      "out of",comb(49,9),flush=True)

# Encode rules by shape in deterministic order so the next run can
# reconstruct them without filesystem persistence.
shapes=[(w,i,j) for w in range(5,53)
        for i,j in combinations(range(1,(w-1)//2+1),2)]
blocked=bytearray((len(shapes)+7)//8)
counts=Counter()
partial=[]
scores=Counter()
wins=set()
for k,(w,i,j) in enumerate(shapes):
    for reciprocal in (False,True):
        z=finite_ratios(w,i,j,reciprocal)
        if z is None: continue
        xs=z[0]
        counts[("reciprocal" if reciprocal else "direct",bool(xs))]+=1
        allowed_t=set()
        for x in xs:
            for t in range(53-w):
                u=x-t
                if u<=0: continue
                H=hits(u)
                if not {0,1,51,52}.issubset(H): continue
                scores[len(H)]+=1
                if len(H)>=13:
                    allowed_t.add(t)
                    wins.add((u.numerator**2,u.numerator*u.denominator,H))
        if not allowed_t:
            blocked[k//8] |= 1<<(k%8)
        else:
            partial.append((w,i,j,sorted(allowed_t)))
        break
    else:
        counts["unresolved"]+=1

rules=set()
for k,(w,i,j) in enumerate(shapes):
    if (blocked[k//8]>>(k%8))&1:
        for t in range(53-w):
            rules.add(tuple(t+s for s in (0,i,j,w-j,w-i,w)))
print("Certified symmetric shape outcomes",dict(counts))
print("Symmetric placements excluded",len(rules),"restricted placements",partial)
for S in [(0,11,14,17,32,47),(11,14,17,32,47,52),(0,1,4,14,17,32),
          (0,2,15,29,42,44),(0,1,8,44,51,52)]:
    S=tuple(s-min(S) for s in S)
    w=max(S)
    for shape in (S,tuple(sorted(w-s for s in S))):
        for d in range(1,52//w+1):
            for t in range(53-d*w):
                rules.add(tuple(t+d*s for s in shape))
E={0,1,51,52}
reduced={tuple(s for s in S if s not in E) for S in rules}
print("Including explicit log shapes",len(rules),"reduced sizes",dict(Counter(map(len,reduced))))
print("Endpoint-compatible finite-ratio score histogram",dict(scores),"wins",sorted(wins))
print("Shape count",len(shapes),"exclusion bits (base85)",b85encode(blocked).decode())
print("Seconds",round(monotonic()-start,2))
```
