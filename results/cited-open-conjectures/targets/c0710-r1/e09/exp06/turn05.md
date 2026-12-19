```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
import sympy as sp

# Same fixed-squareclass experiment. Complete the divisors of 30, including
# d=6 as a positive control: its upper bound must allow 1+24i.
def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D:
            D[k]=x
            return
        x ^= D[k]

@lru_cache(maxsize=250000)
def loc(z,p):
    assert z
    v=0
    while z%p==0:
        z//=p
        v^=1
    if p==2:
        return v|{1:0,3:6,5:4,7:2}[z%8]
    return v|(2 if pow(z%p,(p-1)//2,p)!=1 else 0)

def image(A,B,p):
    w=3 if p==2 else 2
    D={}
    def sample(z,den):
        f=[z,z+A*den*den,z+B*den*den]
        if 0 in f:
            i=f.index(0)
            f[i]=f[(i+1)%3]*f[(i+2)%3]
        a,b,c=(loc(k,p) for k in f)
        if a^b^c==0:
            insert(D,a|(b<<w))
    for root in (0,-A,-B):
        sample(root,1)
    for den in (1,p):
        for j in range(15):
            for root in (0,-A,-B):
                for u in ((1,3,5,7) if p==2 else range(1,p)):
                    if len(D)==w:
                        return tuple(D.values())
                    sample(root*den**2+u*p**j,den)
    assert len(D)==w,(A,B,p)
    return tuple(D.values())

@lru_cache(None)
def chars(w,L):
    return [c for c in range(1,1<<(2*w)) if all(
        (c&b).bit_count()%2==0 for b in L)]

def bound(A,B):
    S=tuple(map(int,sp.factorint(2*A*B*(B-A))))
    G=(-1,)+S
    m=len(G)
    D={}
    insert(D,1|(1<<m))
    for p in S:
        w=3 if p==2 else 2
        L=image(A,B,p)
        col=[loc(z,p) for z in G]
        col += [z<<w for z in col]
        for c in chars(w,L):
            insert(D,sum(((c&z).bit_count()%2)<<i for i,z in enumerate(col)))
    b=2*m-len(D)-2
    assert b>=0
    return b

def sq(z):
    z=F(z)
    if z<0:
        return None
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    return F(a,b) if a*a==z.numerator and b*b==z.denominator else None

Z=sp.symbols('Z')
def projection(A,B):
    roots=(F(0),F(-A),F(-B))
    def halves(x):
        rr=[sq(x-e) for e in roots]
        if None in rr:
            return set()
        return {x+a*b+b*c+c*a for a,b,c in product(*[(r,-r) for r in rr])}
    four=set().union(*(halves(x) for x in roots))
    xs=set(roots)|four|set().union(*(halves(x) for x in four))
    f3=sp.Poly(3*Z**4+4*(A+B)*Z**3+6*A*B*Z**2-(A*B)**2,Z)
    for z in f3.ground_roots():
        x=F(int(z.p),int(z.q))
        if sq(x*(x+A)*(x+B)) is not None:
            xs.add(x)
            for i,e in enumerate(roots):
                xs.add(e+(e-roots[(i+1)%3])*(e-roots[(i+2)%3])/(x-e))
    assert 1+sum(1 if x in roots else 2 for x in xs) in (4,8,12,16)
    assert all(sq(x*(x+A)*(x+B)) is not None for x in xs)
    return tuple(x for x in xs if all(sq(x-e) is not None for e in roots))

@lru_cache(None)
def canonical(A,B):
    b=bound(A,B)
    return b,projection(A,B) if b==0 else ()

@lru_cache(None)
def squarepart(n):
    return int(sp.prod(p**(k//2) for p,k in sp.factorint(n).items()))

def hits(a,q):
    return tuple(i for i in range(57) if a+i*q>=0 and isqrt(a+i*q)**2==a+i*q)

def extremal(solved):
    forbid=[[0]*57 for _ in range(57)]
    for h,t in solved:
        for i in range(57-t):
            forbid[i][i+h] |= 1<<(i+t)
    peak=0
    count=0
    example=()
    def visit(I,available):
        nonlocal peak,count,example
        n=len(I)
        if n>peak:
            peak,count,example=n,0,I
        if n==peak:
            count+=57-I[-1]
        while available and n+available.bit_count()>=peak:
            bit=available&-available
            j=bit.bit_length()-1
            available^=bit
            nxt=available
            for i in I:
                nxt &= ~forbid[i][j]
            if n+1+nxt.bit_count()>=peak:
                visit(I+(j,),nxt)
    visit((0,),(1<<57)-2)
    assert all((s-r,t-r) not in solved for r,s,t in combinations(example,3))
    return peak,count,example

for d in (6,10,2,3,5,15):
    hist=Counter()
    solved={}
    windows=set()
    for t in range(2,57):
        for h in range(1,t):
            k=squarepart(d*gcd(h,t))**2
            b,xs=canonical(d*h//k,d*t//k)
            hist[b]+=1
            if b==0:
                solved[h,t]={k*x for x in xs}
                for x in solved[h,t]:
                    c=sq(x)
                    q=d*c.denominator**2
                    for left in range(57-t):
                        windows.add((c.numerator**2-left*q,q))
    assert sum(hist.values())==1540
    blocks=Counter()
    for tail in combinations(range(1,19),4):
        I=(0,)+tail
        if I==(0,1,3,7,8) or any(b-a==c-b==e-c for a,b,c,e in combinations(I,4)):
            continue
        pr=[{x-d*r for x in solved[s-r,t-r]} for r,s,t in combinations(I,3)
            if (s-r,t-r) in solved]
        if not pr:
            blocks["no finite projection"]+=1
        elif any(all(sq(u+d*i) is not None for i in I) for u in set.intersection(*pr)):
            blocks["exhausted, realized"]+=1
        else:
            blocks["exhausted, impossible"]+=1
    assert sum(blocks.values())==2928
    peak,count,example=extremal(solved)
    finite=max((len(hits(a,q)) for a,q in windows),default=0)
    print("d",d,"bounds",sorted(hist.items()),"blocks",dict(blocks),
          "distinct finite windows",len(windows),"best finite hit count",finite,
          "avoider peak",peak,"translated maximizing masks",count,"example",example,
          "certified upper",max(peak,finite),flush=True)
    for a,q in sorted(windows):
        H=hits(a,q)
        if len(H)>=13:
            print("COUNTEREXAMPLE",57,q,a,H,flush=True)
            raise SystemExit
    if d==6:
        H=hits(1,24)
        assert len(H)==12 and max(peak,finite)>=12
        print("positive control",H,"contains finite projection",
              any((s-r,t-r) in solved for r,s,t in combinations(H,3)),flush=True)
```
