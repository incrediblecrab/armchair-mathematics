```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from math import gcd
from collections import Counter
import importlib.util, shutil

work = Path(mkdtemp(prefix="sixhit7_", dir="."))
print("Scratch directory:", work)
print("Optional arithmetic tools:", {n:shutil.which(n) for n in ("sage","gp","magma")})
print("Optional Python modules:", {n:bool(importlib.util.find_spec(n)) for n in ("cypari2","sage","pysat")})

src = r'''
from itertools import combinations
from math import gcd, prod
from functools import lru_cache

def canon(S):
    g=gcd(*(s-S[0] for s in S))
    T=tuple((s-S[0])//g for s in S)
    return min(T,tuple(T[-1]-s for s in reversed(T)))

@lru_cache(None)
def primes(n):
    n=abs(n); out=[]; p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p+=1 if p==2 else 2
    if n>1: out.append(n)
    return tuple(out)

def insert(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:
            B[k]=v
            return True
        v^=B[k]
    return False

def chart(S):
    L=prod(S[1:])
    return tuple(sorted(-L//i for i in S[1:])), L

def sc(x,p):
    assert x
    if p==0: return int(x<0)
    v=0
    while x%p==0: x//=p; v^=1
    if p==2:
        u=x%8
        return v*4+int(u in (3,7))+2*int(u in (3,5))
    return v*2+int(pow(x%p,(p-1)//2,p)!=1)

def dual(c,p):
    # Hilbert symbol against c, expressed in the bit basis used by sc.
    if p==0: return c
    if p==2: return (c&1) | ((c&2)<<1) | ((c&4)>>1)
    v=c>>1; return v+2*((c&1)^(v*(p%4==3)))

def local(e,p):
    n=len(e); g=(n-1)//2
    target={0:g,2:3*g}.get(p,2*g)
    bits=1 if not p else 3 if p==2 else 2
    B={}; found=[]
    def add(cs):
        h=0
        for c in cs: h^=c
        assert h==0
        v=sum(c<<(bits*i) for i,c in enumerate(cs))
        if insert(B,v): found.append(tuple(cs))
    for j in range(n):
        cs=[sc(e[j]-b,p) if j!=i else 0 for i,b in enumerate(e)]
        for i in range(n):
            if i!=j: cs[j]^=cs[i]
        add(cs)
    if p==0 or len(B)==target: return found
    def tryx(num,den):
        vs=[num-den*b for b in e]
        if 0 in vs: return
        cs=[sc(v,p) for v in vs] # den is a square
        h=0
        for c in cs: h^=c
        if not h: add(cs)
    for x in range(-12,33):
        tryx(x,1)
        if len(B)==target: return found
    dep=0
    for a,b in combinations(e,2):
        t=a-b; k=0
        while t%p==0: t//=p; k+=1
        dep=max(dep,k)
    for k in range(-2,dep+(7 if p==2 else 3)):
        for b in e:
            for u in range(1,16 if p==2 else min(2*p,65)):
                if u%p==0: continue
                den=p**(-2*k) if k<0 else 1
                tryx(den*b+(p**k if k>=0 else p**(-k))*u,den)
                if len(B)==target: return found
    assert len(B)<=target
    return found

def descent(e,detail=False):
    # Odd monic split model. The norm is square, so the final global
    # squareclass coordinate is the product of the preceding ones.
    n=len(e); P={2}
    for a,b in combinations(e,2): P.update(primes(a-b))
    P=sorted(P); gens=[-1]+P; w=len(gens); cols=(n-1)*w
    B={}; log=[]
    for p in [0]+P:
        gs=[sc(v,p) for v in gens]; im=local(e,p)
        for loc in im:
            row=0
            for i in range(n-1):
                d=dual(loc[i]^loc[-1],p)
                word=sum(((d&s).bit_count()%2)<<j for j,s in enumerate(gs))
                row|=word<<(w*i)
            insert(B,row)
        log.append((p,len(im),len(B)))
    upper=cols-len(B)-(n-1)
    assert upper>=0
    return (upper,cols,log) if detail else upper

def addmod(P,Q,e,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if (y+w)%p==0: return None
        m=sum((x-e[i])*(x-e[(i+1)%3]) for i in range(3))*pow(2*y,-1,p)%p
    else: m=(w-y)*pow(z-x,-1,p)%p
    a=(m*m+sum(e)-x-z)%p
    return a,(m*(x-a)-y)%p

def mulmod(k,P,e,p):
    R=None
    while k:
        if k&1: R=addmod(R,P,e,p)
        k//=2
        if k: P=addmod(P,P,e,p)
    return R
'''
(work/"arith.py").write_text(src)
exec(src)
# Coverage preprocessing only: a rank-zero four-hit quotient must have
# [24]P0=0 by Mazur. Screen for those quartets before expensive descents.
quart=set()
for I in combinations(range(1,57),3):
    quart.add(canon((0,)+I))
tors=[]
for T in sorted(quart):
    e,L=chart(T)
    if all(mulmod(24,(0,L%p),e,p) is None for p in (59,61)):
        tors.append(T)
(work/"tors.txt").write_text(repr(tors))
print("Primitive quartet classes:",len(quart),"passing two necessary torsion tests:",len(tors))
print("Torsion-screen pass counts by symmetry:",Counter(t[1]+t[2]==t[3] for t in tors))
print("Descent sanity check for four consecutive indices:",descent(chart((0,1,2,3))[0],True))
```
