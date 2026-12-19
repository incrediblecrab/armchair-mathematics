```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import isqrt
import numpy as np
import sympy as sp

short = {
    30: [0,2,4,1,29,16,2,85,234,32,1171,3596,58,13268,28208,36994,108708],
    510: [0,1,0,0,13,40,7,32,134,668,270,2074,2308,567,256,1052,49288],
}

def short_survivors(rows,expected):
    pairs = [(1<<(t-1)) | (1<<(t-h-1)) for t,row in enumerate(rows,2)
             for h in range(1,t) if row>>(h-1)&1]
    memory = (1<<18)-1
    @lru_cache(None)
    def legal(s):
        return all(s&p != p for p in pairs)
    @lru_cache(None)
    def mx(s,n):
        if not n:
            return 0
        z = (s<<1)&memory
        return max(mx(z,n-1),1+mx(z|1,n-1) if legal(s) else 0)
    def gen(s,n,need,mask):
        if need==0:
            yield mask
            return
        if mx(s,n)<need:
            return
        z = (s<<1)&memory
        yield from gen(z,n-1,need,mask)
        if legal(s):
            yield from gen(z|1,n-1,need-1,mask | (1<<(57-n)))
    arr = np.fromiter(gen(0,57,13,0),dtype=np.uint64)
    assert len(arr)==expected
    mx.cache_clear()
    legal.cache_clear()
    return arr

def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D:
            D[k]=x
            break
        x ^= D[k]

@lru_cache(None)
def loc(z,p):
    assert z
    v=0
    while z%p==0:
        v^=1
        z//=p
    if p==2:
        return v|{1:0,3:6,5:4,7:2}[z%8]
    return v | (2 if pow(z%p,(p-1)//2,p)!=1 else 0)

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
        for chi in range(1,1<<(2*w)):
            if not any((chi&x).bit_count()%2 for x in L):
                insert(D,sum(((chi&x).bit_count()%2)<<i for i,x in enumerate(col)))
    b=2*m-len(D)-2
    assert b>=0
    return b

def sq(x):
    x=F(x)
    if x<0:
        return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None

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
    return sorted(x for x in xs if all(sq(x-e) is not None for e in roots))

for d,expected in ((30,63666),(510,839231)):
    arr=short_survivors(short[d],expected)
    print("d",d,"initial 13-masks",len(arr),flush=True)
    for t in range(19,57):
        hist=Counter()
        solved=0
        projections=[]
        best=0
        before=len(arr)
        # Complete each row, even if its first few triples exhaust the masks.
        for h in range(1,t):
            b=bound(d*h,d*t)
            hist[b]+=1
            if b:
                continue
            solved |= 1<<(h-1)
            for x in projection(d*h,d*t):
                c=sq(x)
                q=d*c.denominator**2
                projections.append((h,str(x)))
                for left in range(57-t):
                    a=c.numerator**2-left*q
                    hits=[i for i in range(57) if a+i*q>=0 and isqrt(a+i*q)**2==a+i*q]
                    best=max(best,len(hits))
                    if len(hits)>=13:
                        print("COUNTEREXAMPLE",57,q,a,hits,flush=True)
                        raise SystemExit
            arr=arr[(arr & (arr>>h) & (arr>>t))==0]
        print("span",t,"rank bounds",sorted(hist.items()),"rank-zero mask",solved,
              "compatible (h,X)",projections,"best finite window",best,
              "13-masks",before,"->",len(arr),flush=True)
        if not len(arr):
            break
    if len(arr):
        print("unresolved example",[i for i in range(57) if int(arr[0])>>i&1],flush=True)
    loc.cache_clear()
```
