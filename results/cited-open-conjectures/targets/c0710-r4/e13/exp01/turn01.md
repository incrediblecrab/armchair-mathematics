```python
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
import sympy as sp

# Shapes are primitive, up to translation, dilation and reflection.
# For (0,b,c,d), t is the slope after normalizing the first square to 1:
# X=b*c*d*t, Y^2=(X+c*d)(X+b*d)(X+b*c).  P=(0,b*c*d) is rational.
def shapes():
    for d in range(3,57):
        for b,c in combinations(range(1,d),2):
            if gcd(gcd(b,c),d)==1 and (b,c)<=(d-c,d-b):
                yield b,c,d

def torsion_possible(b,c,d):
    # Full rational 2-torsion: Mazur gives exponent dividing 8 or 6.
    # Good reduction at 1009. Non-torsion here means positive rank over Q.
    p=1009
    A=(b*c+b*d+c*d)%p
    B=(b*c*d*(b+c+d))%p
    P=(0,b*c*d%p)
    def add(S,T):
        if S is None: return T
        if T is None: return S
        x,y=S; u,v=T
        if x==u and (y+v)%p==0: return None
        m=((3*x*x+2*A*x+B)*pow(2*y,-1,p) if x==u
           else (v-y)*pow(u-x,-1,p))%p
        z=(m*m-A-x-u)%p
        return z,(m*(x-z)-y)%p
    D=add(P,P)
    F=add(D,D)
    return add(F,F) is None or add(F,D) is None

def independent(rows):
    basis={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i not in basis:
                basis[i]=v
                break
            v ^= basis[i]
    return list(basis.values())

def loc(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p
        v^=1
    u=(n%8)//2 if p==2 else int(pow(n%p,(p-1)//2,p)!=1)
    return v+2*u

def upper(e):
    dif=[e[j]-e[i] for i,j in combinations(range(3),2)]
    primes=sorted({2}.union(*(sp.factorint(n).keys() for n in dif)))
    gens=[-1]+primes
    n=len(gens)
    # At infinity X-e[0] >= 0. The sign of X-e[1] is unrestricted.
    rows=[1]
    missed=[]
    for p in primes:
        k=3 if p==2 else 2
        span={0}
        def put(v):
            if v not in span:
                span.update([z^v for z in span])
        def test(h,den=1):
            a=[h-den*r for r in e]
            if 0 in a:
                j=a.index(0)
                a[j]=a[(j+1)%3]*a[(j+2)%3]
            v=[loc(j,p) for j in a]
            if v[0]^v[1]^v[2]==0:
                put(v[0] | (v[1]<<k))
        for r in e: test(r)
        # den is a square, so the two Kummer coordinates need no correction.
        if p==2:
            for h in range(1,32,2): test(h,4)
        scale=1
        while len(span)<(1<<k) and scale<=8*p*p*max(dif):
            for r in e:
                for u in (range(1,8,2) if p==2 else range(1,p)):
                    test(r+scale*u)
                if len(span)==1<<k: break
            scale*=p
        # The local image has dimension 2 at odd p and 3 at 2.
        # An incomplete local span must NEVER be used to exclude a class.
        assert len(span)<=1<<k
        if len(span)<1<<k:
            missed.append(p)
            continue
        v=[loc(g,p) for g in gens]
        cols=v+[z<<k for z in v]
        for w in range(1,1<<(2*k)):
            if all((w&s).bit_count()%2==0 for s in span):
                rows.append(sum(((w&z).bit_count()%2)<<j for j,z in enumerate(cols)))
    return 2*n-len(independent(rows))-2,tuple(missed)

def sq(n):
    return n>=0 and isqrt(n)**2==n

def torsion_x(e):
    # All finite torsion abscissae. Halve the 2-torsion twice for the
    # 2-primary part. If there is no 4-torsion, also check 3 and 6.
    xs=set(e)
    last=set(e)
    for _ in range(2):
        new=set()
        for x in last:
            if all(sq(x-r) for r in e):
                a,b,c=(isqrt(x-r) for r in e)
                for v in (b,-b):
                    for w in (c,-c):
                        new.add(x+a*v+a*w+v*w)
        last=new-xs
        xs.update(last)
    if len(xs)==3:
        A=-sum(e); B=sum(s*t for s,t in combinations(e,2)); C=-e[0]*e[1]*e[2]
        z=sp.Symbol("z")
        f=sp.Poly(3*z**4+4*A*z**3+6*B*z*z+12*C*z+4*A*C-B*B,z)
        for x in f.ground_roots():
            if x.q!=1: continue  # integral model: also follows from the monic short-model scaling at 3; checked below separately
            x=int(x)
            if not sq((x-e[0])*(x-e[1])*(x-e[2])): continue
            xs.add(x)
            for i,r in enumerate(e):
                h=(r-e[(i+1)%3])*(r-e[(i+2)%3])
                assert h%(x-r)==0
                xs.add(r+h//(x-r))
        # A nonintegral rational root of the 3-division polynomial can
        # have denominator only 3; its cubic then has odd 3-adic valuation.
        assert all(x.q in (1,3) for x in f.ground_roots())
    return xs

counts=Counter()
rank0=[]
useful=[]
for b,c,d in shapes():
    counts["primitive_shapes"]+=1
    if not torsion_possible(b,c,d): continue
    counts["pass_modular_torsion_test"]+=1
    e=(-c*d,-b*d,-b*c)
    r,miss=upper(e)
    assert r>=0
    counts["rank_upper_"+str(r)]+=1
    if miss: counts["incomplete_local_images"]+=1
    if r: continue
    rank0.append((b,c,d))
    M=b*c*d
    xs=torsion_x(e)
    assert 0 in xs
    for X in sorted(xs-{0}):
        if min(M+s*X for s in (0,b,c,d))<=0: continue
        if all(sq(M*(M+s*X)) for s in (b,c,d)):
            g=gcd(X,M)
            useful.append((b,c,d,X//g,M//g))
print("Shape and certified descent counts:",dict(counts))
print("Rank-zero shapes with nonconstant positive-square realizations; entries (b,c,d,t_num,t_den):",useful)
# Compact exact table for a subsequent unrestricted SAT run.
import base64,zlib
print("Rank-zero table (zlib/base85, three unsigned bytes per shape):")
print(base64.b85encode(zlib.compress(bytes(v for row in rank0 for v in row),9)).decode())
```
