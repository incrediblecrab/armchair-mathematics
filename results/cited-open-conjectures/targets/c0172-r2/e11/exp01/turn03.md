```python
from functools import lru_cache
from itertools import product
from time import monotonic

# All tables are downward closed under simultaneous weakening of guarantees.
# 15 means "already satisfied", including satisfaction by a missing-color guard.
L=(1,2,4,8,3,5,9,6,10,12,15)
def cap(x): return 15 if x.bit_count()>=3 else x
@lru_cache(None)
def box(t):
    r=0
    for v in product(*[[j for j,s in enumerate(L) if s&m==s] for m in t]):
        i=0
        for j in v: i=11*i+j
        r|=1<<i
    return r
@lru_cache(None)
def maxima(q,k):
    t=[]
    while q:
        i=q.bit_length()-1
        z=[]
        for _ in range(k):
            i,j=divmod(i,11); z.append(L[j])
        x=tuple(reversed(z))
        t.append(x)
        q &= ~box(x)
    return tuple(t)
def insert(D,T,w):
    if any(all(a&b==a for a,b in zip(U,T)) for U in D): return 0
    for U in list(D):
        if all(a&b==b for a,b in zip(U,T)): del D[U]
    D[T]=w
    return 1
def table(fn): return tuple(fn(a,b) for a in range(4) for b in range(4))
edge=table(lambda a,b:box((1<<b,1<<a)))
@lru_cache(None)
def polygon(A,B,ear,m):
    def row(a,b):
        r=0
        for c in range(4):
            if m and len({a,b,c})<3: continue
            for u,v in maxima(A[4*a+c],2):
                for w,z in maxima(B[4*c+b],2):
                    if not m and (v|w).bit_count()<(2 if ear else 3): continue
                    r|=box((15,15) if m else (cap(u|1<<b),cap(z|1<<a)))
        return r
    return table(row)
P={}
for rnd in range(1,100):
    n=0
    I=[(edge,"e",True)]+[(s,t,False) for s,t in P.items()]
    for A,x,ex in I:
        for B,y,ey in I:
            for m in (0,1):
                n+=insert(P,polygon(A,B,ex and ey,m),(m,x,y))
    print("neutral polygon",rnd,"frontier",len(P),"insertions",n,flush=True)
    if not n: break
assert not n
print("polygon representatives",list(P.values()),flush=True)
# Now use h=0 by color symmetry. The three stored guarantees are for
# the first rim vertex, last rim vertex, and the still-open hub.
def sector(A,m):
    def row(a,b):
        if m and len({0,a,b})<3: return 0
        r=0
        for u,v in maxima(A[4*a+b],2):
            r |= box((15,15,15) if m else (cap(u|1),cap(v|1),(1<<a)|(1<<b)))
        return r
    return table(row)
@lru_cache(None)
def chain(A,B):
    def row(a,b):
        r=0
        for c in range(4):
            for u,v,h in maxima(A[4*a+c],3):
                for w,z,j in maxima(B[4*c+b],3):
                    # An internal rim vertex has at least three distinct
                    # neighbors. Do not apply this test to the hub.
                    if (v|w).bit_count()>=3:
                        r|=box((u,z,cap(h|j)))
        return r
    return table(row)
S={}
for A,x in [(edge,"e")]+list(P.items()):
    for m in (0,1): insert(S,sector(A,m),(m,x))
print("one neutral wheel sector",len(S),"representatives",list(S.values()),flush=True)
# Separate lengths 1, 2, and >=3, so closing the wheel cannot make a digon.
D2={}
for A,x in S.items():
    for B,y in S.items(): insert(D2,chain(A,B),(x,y))
print("two neutral sectors",len(D2),flush=True)
D={}
for A,x in D2.items():
    for B,y in S.items(): insert(D,chain(A,B),x+(y,))
start=monotonic()
for rnd in range(1,100):
    n=0
    for A,x in list(D.items()):
        for B,y in S.items(): n+=insert(D,chain(A,B),x+(y,))
    print("neutral chains >=3",rnd,"frontier",len(D),"insertions",n,
          "seconds",round(monotonic()-start,2),flush=True)
    if not n or monotonic()-start>210: break
if not n:
    print("closed neutral chain representative lengths",sorted(map(len,D.values())),flush=True)
```
