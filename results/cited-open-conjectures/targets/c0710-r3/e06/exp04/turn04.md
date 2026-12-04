```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce, lru_cache
from math import gcd, prod, isqrt
from collections import Counter
import zlib, base64
from sympy import factorint

# Reconstruct the four-index baseline before crediting any six-index cut.
@lru_cache(None)
def primes(n):
    return tuple(map(int, factorint(abs(n))))

@lru_cache(None)
def qr(p):
    return {i*i % p for i in range(1,p)}

@lru_cache(120000)
def loc(a,p):
    assert a
    v=0
    while a%p==0:
        a//=p
        v^=1
    return v+2*((a%8)//2 if p==2 else int(a%p not in qr(p)))

def insert(B,v):
    while v:
        i=v.bit_length()-1
        if i not in B:
            B[i]=v
            return
        v^=B[i]

def rankbound(r):
    ps=sorted({2}.union(*(primes(a-b) for a,b in combinations(r,2))))
    gens=[(1,-1)]+[(s,1) for s in ps]+[(1,s) for s in ps]
    eq={}
    for p in ps:
        w=3 if p==2 else 2
        B={}
        for i,t in enumerate(r):
            u=[t-s if t!=s else prod(t-k for k in r if k!=t) for s in r]
            insert(B,loc(u[0],p) | loc(u[1],p)<<w)
        def sample(n,den):
            u=[n-den*t for t in r]
            if 0 not in u:
                a,b,c=(loc(v,p) for v in u)
                if a^b^c==0:
                    insert(B,a | b<<w)
        if p==2 and len(B)<w:
            for n in (1,3,5,7):
                sample(n,4)
        if len(B)<w:
            dif=[abs(a-b) for a,b in combinations(r,2)]
            k=0
            while any(x%p==0 for x in dif):
                dif=[x//p if x%p==0 else x for x in dif]
                k+=1
            for j in range(k+5):
                for t in r:
                    for u in ((1,3,5,7) if p==2 else range(1,p)):
                        sample(t+u*p**j,1)
                        if len(B)==w: break
                    if len(B)==w: break
                if len(B)==w: break
        assert len(B)==w
        cols=[loc(a,p)|loc(b,p)<<w for a,b in gens]
        for m in range(1,1<<(2*w)):
            if all((m&v).bit_count()%2==0 for v in B.values()):
                insert(eq,sum(((m&v).bit_count()%2)<<j for j,v in enumerate(cols)))
    ans=len(gens)-len(eq)-2
    assert ans>=0
    return ans

def rt(n):
    n=F(n)
    if n<0: return None
    a,b=isqrt(n.numerator),isqrt(n.denominator)
    return F(a,b) if a*a==n.numerator and b*b==n.denominator else None

def f(x,r):
    return prod(x-t for t in r)

def rev(s):
    return tuple(s[-1]-t for t in s[::-1])

def four_quotient(i,j,k):
    # X=ijk/t, roots (-jk,-ik,-ij); R=(0,ijk) is never 2-torsion.
    r=(-j*k,-i*k,-i*j)
    L=i*j*k
    x2=F((i+j+k)**2,4)+sum(r)
    if x2 in r: return r,L,x2,4
    a=-sum(r)
    b=sum(v*w for v,w in combinations(r,2))
    c=-prod(r)
    if 3*x2**4+4*a*x2**3+6*b*x2*x2+12*c*x2+4*a*c-b*b==0:
        return r,L,x2,3 if x2==0 else 6
    y2sq=f(x2,r)
    x4=(3*x2*x2+2*a*x2+b)**2/(4*y2sq)-a-2*x2
    return r,L,x2,8 if x4 in r else 0

def four_torsion_x(r,x2,order):
    xs=set(map(F,r))
    if order in (3,6):
        xs.add(x2)
        for t in r:
            xs.add(t+prod(t-v for v in r if v!=t)/(x2-t))
    else:
        last=set(xs)
        for _ in range(2):
            new=set()
            for u in last:
                a,b,c=[rt(u-s) for s in r]
                if None not in (a,b,c):
                    for sb,sc in product((-1,1),repeat=2):
                        new.add(u+sb*a*b+sc*a*c+sb*sc*b*c)
            last=new-xs
            xs|=new
    assert all(rt(f(x,r)) is not None for x in xs)
    return xs

def mask(s):
    return sum(1<<i for i in s)

def sq(n):
    return n>=0 and isqrt(n)**2==n

def placements(s):
    for k in range(1,56//s[-1]+1):
        m=mask([k*i for i in s])
        for b in range(57-k*s[-1]):
            yield m<<b

def code(bits):
    n=len(bits)
    buf=sum(v<<i for i,v in enumerate(bits)).to_bytes((n+7)//8,'little')
    return base64.b85encode(zlib.compress(buf,9)).decode()

four=[]
fourcuts=set()
fourbits=[]
fourlifts=[]
orders=Counter()
for k in range(3,57):
    for i,j in combinations(range(1,k),2):
        s=(0,i,j,k)
        if gcd(gcd(i,j),k)>1 or s>rev(s): continue
        r,L,x2,o=four_quotient(i,j,k)
        ok=bool(o and rankbound(r)==0)
        fourbits.append(int(ok))
        if not ok: continue
        four.append(s)
        orders[o]+=1
        for x in four_torsion_x(r,x2,o):
            if x<=0: continue
            slope=x/L
            u,v=slope.as_integer_ratio()
            if not all(sq(v*v+n*u*v) for n in s): continue
            maxima=[]
            for d in range(1,56//k+1):
                u,v=(slope/d).as_integer_ratio()
                hits=[n for n in range(d*k-56,57) if sq(v*v+n*u*v)]
                maxima.append(max(sum(b<=n<b+57 for n in hits)
                                  for b in range(d*k-56,1)))
            assert max(maxima)<13
            fourlifts.append((s,slope,maxima))
        # Also check the reverse orientation rather than presuming a positive-q
        # realization reverses to a positive-q realization of the same shape.
        s2=rev(s)
        if s2!=s:
            _,i2,j2,k2=s2
            r2,L2,x22,o2=four_quotient(i2,j2,k2)
            assert o2
            for x in four_torsion_x(r2,x22,o2):
                if x<=0: continue
                slope=x/L2
                u,v=slope.as_integer_ratio()
                if not all(sq(v*v+n*u*v) for n in s2): continue
                maxima=[]
                for d in range(1,56//k+1):
                    u,v=(slope/d).as_integer_ratio()
                    hits=[n for n in range(d*k-56,57) if sq(v*v+n*u*v)]
                    maxima.append(max(sum(b<=n<b+57 for n in hits)
                                      for b in range(d*k-56,1)))
                assert max(maxima)<13
                fourlifts.append((s2,slope,maxima))
        fourcuts.update(placements(s))
        fourcuts.update(placements(rev(s)))

print("four tested / rank zero / placements / orders of R:",
      len(fourbits),len(four),len(fourcuts),dict(orders))
print("all actual positive four-slopes, max window hits by dilation:",fourlifts)
print("four membership bitmap:",code(fourbits))

sixbits=[]
residual=Counter()
sixcuts=set()
T=(0,1,11,13,30,45)
tcuts={mask([b+i for i in s]) for b in range(12) for s in (T,rev(T))}
for c in range(5,57):
    for a,b in combinations(range(1+(c%2==0),c,2),2):
        s=tuple(sorted((c+sg*d)//2 for d in (a,b,c) for sg in (-1,1)))
        if reduce(gcd,s)!=1: continue
        # Any contained cut remains a cut under dilation and translation.
        if any(mask(t) in fourcuts for t in combinations(s,4)):
            sixbits.append(0)
            continue
        e=(a*a,b*b,c*c)
        U=rankbound(e)==0
        Z=False
        if a+b==c or a*a+b*b==c*c:
            D=prod(e)
            Z=rankbound(tuple(-D//t for t in e))==0
        sixbits.append(int(U or Z))
        if U or Z:
            ms=set(placements(s))
            assert ms.isdisjoint(tcuts)
            sixcuts.update(ms)
            key=('U' if U else '')+('Z' if Z else '')
            residual[key,'shapes']+=1
            residual[key,'placements']+=len(ms)

print("six filters not already containing a rank-zero four, by quotient:",dict(residual))
print("residual six membership bitmap:",code(sixbits))
S=mask([0,1,11,13,20,29,30,37,45,48,51,52,56])
print("cuts contained in supplied S (four,T,residual symmetric six):",
      [sum(s&S==s for s in group) for group in (fourcuts,tcuts,sixcuts)])
print("The 7,112 old five-index masks are not supplied; these are not net survivor counts.")
```
