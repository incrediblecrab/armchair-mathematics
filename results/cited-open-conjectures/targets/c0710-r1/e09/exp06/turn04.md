```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt
import sympy as sp

# Complete the SAME triple projection test through span 56. This also
# bounds the maximum number of hits, not just the number of 13-hit masks.
def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D:
            D[k]=x
            return
        x ^= D[k]

@lru_cache(maxsize=300000)
def loc(z,p):
    assert z
    v=0
    while z%p==0:
        v^=1
        z//=p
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
    assert len(D)==w
    return tuple(D.values())

@lru_cache(None)
def annihilator(w,image_vectors):
    return [c for c in range(1,1<<(2*w)) if all(
        (c&b).bit_count()%2==0 for b in image_vectors)]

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
        for c in annihilator(w,L):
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
    for z in sp.Poly(3*Z**4+4*(A+B)*Z**3+6*A*B*Z**2-(A*B)**2,Z).ground_roots():
        x=F(int(z.p),int(z.q))
        if sq(x*(x+A)*(x+B)) is not None:
            xs.add(x)
            for i,e in enumerate(roots):
                xs.add(e+(e-roots[(i+1)%3])*(e-roots[(i+2)%3])/(x-e))
    assert 1+sum(1 if x in roots else 2 for x in xs) in (4,8,12,16)
    return [x for x in xs if all(sq(x-e) is not None for e in roots)]

def hits(a,q):
    return tuple(i for i in range(57) if a+i*q>=0 and isqrt(a+i*q)**2==a+i*q)

def extremal_avoiders(solved):
    # F[i][j] is the bitset of k>j completing a solved triple i,j,k.
    forbid=[[0]*57 for _ in range(57)]
    for h,t in solved:
        for i in range(57-t):
            forbid[i][i+h] |= 1<<(i+t)
    peak=0
    translated=0
    examples=[]
    def visit(I,available):
        nonlocal peak,translated,examples
        n=len(I)
        if n>peak:
            peak,translated,examples=n,0,[]
        if n==peak:
            translated+=57-I[-1]
            if len(examples)<3:
                examples.append(I)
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
    return peak,translated,examples

for d in (1,30,510):
    hist=Counter()
    solved=set()
    nonempty=[]
    windows=set()
    for t in range(2,57):
        for h in range(1,t):
            b=bound(d*h,d*t)
            hist[b]+=1
            if b==0:
                solved.add((h,t))
                for x in projection(d*h,d*t):
                    nonempty.append((h,t,str(x)))
                    c=sq(x)
                    q=d*c.denominator**2
                    for left in range(57-t):
                        windows.add((c.numerator**2-left*q,q))
    assert sum(hist.values())==1540
    print("d",d,"bounds",sorted(hist.items()),"compatible (h,t,X)",nonempty,flush=True)
    attained=0
    if windows:
        a,q=max(sorted(windows),key=lambda w:len(hits(*w)))
        attained=len(hits(a,q))
        print("finite windows",len(windows),"best (a,q,indices)",a,q,hits(a,q))
    peak,count,examples=extremal_avoiders(solved)
    print("avoider peak",peak,"translated maximizing masks",count,"examples",examples)
    print("certified upper bound",max(peak,attained))
    if d==30:
        print("known lower witness (a,q,indices)",1,120,hits(1,120))
    print(flush=True)
    loc.cache_clear()
```
