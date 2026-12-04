```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
import sympy as sp

# Rebuild a stronger baseline for the short-five coverage test. Use full
# 2-descent, both on four-hit curves and on symmetric six-hit exclusions.
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

def sqrat(x):
    return x >= 0 and sq(x.numerator) and sq(x.denominator)

@lru_cache(None)
def factors(n):
    return tuple((int(p), int(e)) for p,e in sp.factorint(abs(n)).items())

@lru_cache(None)
def primes(n):
    return frozenset(p for p,e in factors(n))

def insert(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return
        x ^= B[k]

@lru_cache(None)
def residues(p):
    return {i*i % p for i in range(1,p)}

@lru_cache(350000)
def local_class(p, x):
    assert x
    if p == 2:
        v = (x & -x).bit_length()-1
        return (0,3,2,1)[((x >> v) % 8)//2] | ((v & 1)<<2)
    parity = 0
    while x % p == 0:
        x //= p
        parity ^= 1
    return int(x % p not in residues(p)) | (parity<<1)

@lru_cache(None)
def annihilators(n, basis):
    B = {}
    for h in range(1,1<<n):
        if all((h & v).bit_count()%2 == 0 for v in basis):
            insert(B,h)
    return tuple(B.values())

def local_image(A,B,p):
    # E: y^2=x(x+A)(x+B). Kummer coordinates are x and x+A
    # modulo squares; at a branch root replace its zero factor by
    # the product of the other two. Generate only with actual Q_p points.
    l = 3 if p==2 else 2
    target = 3 if p==2 else 2  # dim E(Q_p)/2E(Q_p), full rational E[2]
    base = {}
    def add(a,b):
        insert(base,local_class(p,a) | local_class(p,b)<<l)
    add(A*B,A)
    add(-A,(-A)*(B-A))
    def point(m,n2=1):
        a,b,c = m,m+A*n2,m+B*n2
        if not a*b*c:
            return
        v,w = local_class(p,a),local_class(p,b)
        if v^w^local_class(p,c)==0:
            insert(base,v | w<<l)
    if len(base)<target:
        for i in range(1,17):
            for m in (i,-i):
                point(m)
                if p==2 and m%2:
                    point(m,4)
            if len(base)==target:
                break
    if len(base)<target:
        # Sampling is safe: never use an unsaturated local span as an
        # upper bound. These charts resolve neighborhoods of branch roots.
        maxv=0
        for z in (A,B,B-A):
            v=0
            while z%p==0:
                z//=p
                v+=1
            maxv=max(v,maxv)
        units = (1,3,5,7) if p==2 else tuple(range(1,p))
        for e in range(maxv+5):
            step=p**e
            for h in (0,-A,-B):
                for w in units:
                    point(h+step*w)
                    if len(base)==target:
                        break
                if len(base)==target:
                    break
            if len(base)==target:
                break
    assert len(base)<=target
    if len(base)<target:
        return None
    return annihilators(2*l,tuple(sorted(base.values())))

@lru_cache(None)
def positive_dimension(A,B):
    # At every p, odd valuations in two factors must be paired at
    # congruent roots. Work on the real identity component (positive
    # squareclasses). Its global Kummer dimension is rank(E/Q)+1.
    assert 0<A<B
    gens=[]
    P=primes(A) | primes(B) | primes(B-A)
    for p in sorted(P):
        if A%p==B%p==0:
            gens.extend(((p,1),(1,p)))
        elif A%p==0:
            gens.append((p,p))
        elif B%p==0:
            gens.append((p,1))
        else:
            gens.append((1,p))
    eq={}
    for p in sorted(P | {2}):
        rows=local_image(A,B,p)
        if rows is None:
            continue
        l=3 if p==2 else 2
        vals=[local_class(p,d) | local_class(p,e)<<l for d,e in gens]
        for h in rows:
            insert(eq,sum((((h&v).bit_count()&1)<<i) for i,v in enumerate(vals)))
        assert len(gens)-len(eq)>=1
        if len(gens)-len(eq)==1:
            break
    return len(gens)-len(eq)

good_primes=tuple(map(int,sp.primerange(3,104)))
@lru_cache(None)
def pointcount(p,a,b):
    R=residues(p)
    ans=1
    for x in range(p):
        z=x*(x+a)*(x+b)%p
        ans+=1 if not z else 2 if z in R else 0
    return ans

def tors_bound(A,B):
    n=0
    for p in good_primes:
        if A*B*(A-B)%p:
            n=gcd(n,pointcount(p,A%p,B%p))
            if n==4:
                break
    assert n and n%4==0
    return n

def positive_torsion_x(A,B):
    # Under the short integral model, 9*x is integral by Nagell-Lutz.
    # Integrality of 9*x(2P) implies 9*x divides (81*A*B)^2.
    ds=[1]
    for p,e in factors(81*A*B):
        ds=[v*p**i for v in ds for i in range(2*e+1)]
    for K in ds:
        if sq(K*(K+9*A)*(K+9*B)):
            yield F(K,9)

old=int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
old |= 0
j=0; extra=0; new4=[]; audit=Counter()
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1:
            continue
        A,B=b*(d-c),c*(d-b)
        u=(d-b-c)**2
        if u:
            num=(u*u-16*A*B)**2
            den=16*u*(u+4*A)*(u+4*B)
            if num and 4*num!=u*den:
                continue
        dim=positive_dimension(A,B)
        audit[bool(old>>j&1),dim-1]+=1
        if dim==1 and not (old>>j&1):
            ts=[]
            for x in positive_torsion_x(A,B):
                t=(x-b*c)/(b*c*d)
                if t>0 and all(sqrat(1+s*t) for s in (b,c,d)):
                    ts.append(t)
            new4.append(((b,c,d),tuple(sorted(ts))))
            extra |= 1<<j
        j+=1
assert j==499
print("Four-hit full-descent audit (previously classified, rank upper bound):",sorted(audit.items()))
print("Additional complete oriented quartet lists:",[(S,list(map(str,T))) for S,T in new4])
print("Additional quartet bitmap:",hex(extra),flush=True)

# For three pairs h_i,k_i of common sum s, write their differences
# as g*u,g*v,g*w, u<v<w, gcd=1. X=((2a/q+s)/g)^2-w^2 is positive,
# and X,X+A,X+B are all rational squares. Thus the associated point
# lies in 2E(Q), a stronger condition than merely lying in E(Q).
X=sp.Symbol("X")
stats=Counter(); sextbits=0; sextj=0; finite=[]; positive_examples=[]
for w in range(3,57):
    for u,v in combinations(range(1,w),2):
        if gcd(u,v,w)!=1:
            continue
        firstg=1 if u%2==v%2==w%2 else 2
        if firstg*w>56:
            continue
        A,B=w*w-v*v,w*w-u*u
        dim=positive_dimension(A,B)
        stats["primitive tested"]+=1
        if dim!=1:
            sextj+=1
            continue
        stats["rank zero"]+=1
        n=tors_bound(A,B)
        xs=set()
        # By Mazur, a nonidentity member of 2E(Q)_tors with X>0
        # has order 3 or 4. Order 4 requires rational order 8 upstairs.
        if n%12==0:
            f=3*X**4+4*(A+B)*X**3+6*A*B*X**2-(A*B)**2
            xs.update(F(int(z.p),int(z.q)) for z in sp.polys.polytools.ground_roots(f,X) if z>0)
        if n%16==0 and sq(A*B):
            xs.add(F(isqrt(A*B)))
        centers=set()
        for x in xs:
            if all(sqrat(z) for z in (x,x+A,x+B,x+w*w)):
                z=x+w*w
                centers.add(F(isqrt(z.numerator),isqrt(z.denominator)))
        maxhits=0
        for g in range(firstg,56//w+1,firstg):
            for h in range(57-g*w):
                s=2*h+g*w
                T=tuple(sorted((s+sgn*g*z)//2 for z in (u,v,w) for sgn in (-1,1)))
                assert T[0]==h and T[-1]==h+g*w and len(set(T))==6
                for center in centers:
                    ratio=(g*center-s)/2   # a/q
                    t=1/(ratio+h)
                    nn,dd=t.as_integer_ratio()
                    a,q=dd*dd-h*nn*dd,nn*dd
                    hits=tuple(i for i in range(57) if sq(a+q*i))
                    assert set(T)<=set(hits)
                    maxhits=max(maxhits,len(hits))
                    positive_examples.append((len(hits),(u,v,w),g,h,a,q,hits))
        if centers:
            finite.append(((u,v,w),tuple(map(str,sorted(centers))),maxhits))
        if maxhits<13:
            sextbits |= 1<<sextj
            stats["primitive forbidden"]+=1
            stats["positioned forbidden"]+=sum(57-g*w for g in range(firstg,56//w+1,firstg))
        sextj+=1
print("Exact symmetric-six baseline:",dict(stats))
print("Finite nonempty center lists:",finite)
print("Finite six-hit slopes: placements scored",len(positive_examples),
      "best exact witness",max(positive_examples,default=None))
print("Portable six-hit bitmap; bit order w, then (u,v) lexicographic, gcd=1, firstg*w<=56:",
      sextj,hex(sextbits))
```
