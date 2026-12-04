```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from math import comb
from collections import Counter
import time

# If f is the zero-sum indicator on N indexed Boolean variables in rank s,
# deg_F3 f <= 2s. Thus sum_X f(X)t^A(X)w^H(X), expanded at (-1,-1),
# has no term of total degree < N-2s: each monomial of f omits >=N-2s
# variables. A counts selected axis terms and H selected correction terms.
# Test these simultaneous exact mod-3 identities, keeping the affine span
# of the possible *indexed* axis enumerators at each correction length.
types=((0,0),(1,0),(1,1),(2,0),(2,1),(2,2))
@lru_cache(None)
def shapes(d,r,j=0):
    if j==5: return [(r,)] if d==0 else []
    cost=4-sum(types[j])
    return [(n,)+tail for n in range(min(r,d//cost)+1)
            for tail in shapes(d-n*cost,r-n,j+1)]

# Base 2^48 multiplication is exact ordinary polynomial multiplication here:
# no coefficient of any product exceeds 2^40.
W=48
mask=(1<<W)-1
local=[]
for a,b in types:
    local.append(tuple(sum(comb(a,x)*comb(b,y) << (W*(x+y))
                           for x in range(a+1) for y in range(b+1)
                           if (x-y+z)%3==0) for z in range(3)))
@lru_cache(None)
def powers(j,n):
    ps=set(local[j])
    return {prod0(s) for s in combinations_with_replacement(ps,n)}
def prod0(seq):
    p=1
    for v in seq: p*=v
    return p
def polys(sh):
    p={1}
    for j,n in enumerate(sh):
        if n: p={a*b for a in p for b in powers(j,n)}
    return p

# F3 vectors as two disjoint binary masks; pivot has coefficient one.
def add(x,y):
    a,b=x; c,d=y
    e=~(a|b); f=~(c|d)
    return ((a&f)|(e&c)|(b&d),(b&f)|(e&d)|(a&c))
def neg(x): return x[1],x[0]
class Span:
    def __init__(self): self.b={}
    def reduce(self,x,store=False):
        while x[0]|x[1]:
            j=(x[0]|x[1]).bit_length()-1
            if j not in self.b:
                if store: self.b[j]=x if x[0]>>j&1 else neg(x)
                return x
            y=self.b[j]
            x=add(x,neg(y) if x[0]>>j&1 else y)
        return x
def encode(seq):
    a=b=0
    for i,x in enumerate(seq):
        if x%3==1: a|=1<<i
        if x%3==2: b|=1<<i
    return a,b

@lru_cache(maxsize=40000)
def translated(P,A,Q):
    # Coefficients in P(u-1), truncated below u^Q.
    out=[0]*Q
    for a in range(A+1):
        p=(P>>(W*a)&mask)%3
        if p:
            for i in range(min(a+1,Q)):
                out[i]+=p*comb(a,i)*(-1 if (a-i)%2 else 1)
    return encode(out)

def check(sh,cut,drop):
    # Omit cut full axes, project them out, optionally omit correction terms.
    # No lift to length 21 means *some* residues on the omitted axes must
    # defeat extension. Allow these unknown residues to vary independently.
    r=sum(sh)
    A=sum(n*(a+b) for n,(a,b) in zip(sh,types))
    C=41-A-4*cut-drop
    Q=A+C-2*r
    if C<0 or Q<=0: return False
    G=Span()
    rhs=(0,0)
    opts=[set() for _ in range(C+1)]
    P0=prod0(local[j][0]**n for j,n in enumerate(sh))
    missing=powers(5,cut)
    for p in polys(sh):
        vec=None
        for H in range(C+1):
            if H==0 and p!=P0: continue
            if H==0:
                admissible=(p*local[5][0]**cut>>(W*21)&mask)==0
            else:
                admissible=any((p*q>>(W*(21-H))&mask)==0 for q in missing)
            if admissible:
                if vec is None: vec=translated(p,A,Q)
                opts[H].add(vec)
    for H,S in enumerate(opts):
        if not S: return True
        base=next(iter(S))
        sub=Span()
        for v in S:
            sub.reduce(add(v,neg(base)),True)
        def lift(v):
            # j-th Q-bit chunk stores coefficients of u^i v^j, i+j<Q.
            a=b=0
            for j in range(min(H+1,Q)):
                k=comb(H,j)*(-1 if (H-j)%2 else 1)%3
                if k:
                    x,y=v if k==1 else neg(v)
                    m=(1<<(Q-j))-1
                    a|=(x&m)<<(Q*j)
                    b|=(y&m)<<(Q*j)
            return a,b
        k=comb(C,H)%3
        if k: rhs=add(rhs,lift(base if k==1 else neg(base)))
        for v in sub.b.values(): G.reduce(lift(v),True)
    return G.reduce(rhs)!=(0,0)

start=time.monotonic()
for d in range(12):
    unresolved=[]
    cert=Counter()
    for sh in shapes(d,10):
        found=False
        for t in (0,sh[5],*range(1,sh[5])):
            short=sh[:5]+(sh[5]-t,)
            for drop in (0,1,2,3):
                if drop>d+1: continue
                if check(short,t,drop):
                    cert[t,drop]+=1
                    found=True
                    break
            if found: break
        if not found: unresolved.append(sh)
    print("defect",d,"universally excluded",sum(cert.values()),
          "remaining",len(unresolved),"certificates (cut,drop)",dict(cert),flush=True)
    if unresolved: print("remaining shapes",unresolved,flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
