```python
from itertools import product, combinations
from functools import reduce
from operator import and_

# For a two-link excursion 0 -> t -> 0, the two unmarked
# multiplicities on each link are (ut,vt) mod q. Its two slopes
# are distinct and nonzero, and at least one is odd. Rescale t
# by a unit to normalize one odd slope on the first link to 1.
def degrees(q,u,v,e=0):
    return ((u-e)%q + (v-e)%q + e)
def boundary(q,pair):
    a,b=pair
    return [tuple(degrees(q,a*t,b*t,e) for e in (0,1)) for t in range(q)]
def pairmask(U,V):
    out=0
    for (a,b),(c,d) in zip(U,V):
        out |= (1<<(a+c))|(1<<(a+d))|(1<<(b+c))|(1<<(b+d))
    return out
def unpack(M):
    return [i for i in range(M.bit_length()) if M>>i&1]
def addsets(M,N):
    R=0
    while N:
        b=N&-N
        R |= M<<(b.bit_length()-1)
        N-=b
    return R
for q in (4,8,16,32,64):
    pairs=[p for p in combinations(range(1,q),2) if (p[0]|p[1])&1]
    normal=[(1,b) for b in range(2,q)]
    V=[boundary(q,p) for p in pairs]
    masks=[pairmask(boundary(q,p),v) for p in normal for v in V]
    common=reduce(and_,masks)
    print("q",q,"2-link common",unpack(common),
          "normalized profiles missing 2q",sum(not(m>>(2*q)&1) for m in masks),
          "of",len(masks))

# Exhaust all admissible q=8 middle matrices, normalizing the two
# internal carries independently. Their rescaling just scales the two
# rows of the middle matrix by units and preserves admissibility.
q=8
H=2*q-1
Ds=[D for D in product(range(1,q),repeat=4)
    for a,b,c,d in [D] if (a*d-b*c)&1 and (a+b)%q and (c+d)%q and (a,c)<(b,d)]
normal=[(1,b) for b in range(2,q)]
U=[boundary(q,p) for p in normal]
allpairs=[boundary(q,p) for p in combinations(range(1,q),2) if (p[0]|p[1])&1]
C2=reduce(and_,(pairmask(u,v) for u in U for v in allpairs))
C3=(1<<(3*H+1))-1
cases=0
for a,b,c,d in Ds:
    inv=pow(a*d-b*c,-1,q)
    E=[[tuple(degrees(q,inv*(-d*s-b*t),inv*(c*s+a*t),e) for e in (0,1))
        for t in range(q)] for s in range(q)]
    for u in U:
        W=[]
        for t in range(q):
            mask=0
            for s in range(q):
                j,k=E[s][t]
                i,h=u[s]
                mask |= (1<<(i+j))|(1<<(i+k))|(1<<(h+j))|(1<<(h+k))
            W.append(mask)
        for v in U:
            mask=0
            for w,(i,j) in zip(W,v):
                mask |= (w<<i)|(w<<j)
            C3 &= mask
            cases+=1
print("q=8 matrices",len(Ds),"normalized triples",cases,"common",unpack(C3))
forced=[1]
blocks=[(1,(1<<H)|1),(2,C2),(3,C3)]
for r in range(1,3*H+6):
    out=0
    for b,S in blocks:
        if b<=r: out |= addsets(forced[r-b],S)
    forced.append(out)
print("q=8 ranks not certified by concatenation through",len(forced)-1,
      [r for r,M in enumerate(forced) if r>=5 and not(M>>(q*r)&1)])
print("extension period:",H,"links admit degree",q*H,"by taking",q,"whole atoms")

# Can carries restricted to multiples of q/4 handle higher dyadic q
# without using any marks? An exact witness for a word mod 4 scales
# to every lift by multiplying all its multiplicities by q/4.
import random
rng=random.Random(127)
Q=4
liftDs=[D for D in product(range(Q),repeat=4)
        for a,b,c,d in [D] if (a*d-b*c)&1 and (a,c)<(b,d)]
def unmarked(D):
    a,b,c,d=D
    h=pow(a*d-b*c,-1,Q)
    return [[(h*(-d*s-b*t))%Q+(h*(c*s+a*t))%Q for t in range(Q)] for s in range(Q)]
J=[unmarked(D) for D in liftDs]
def unmarked_hit(word):
    r=len(word)
    for start in range(Q):
        v=[int(s==start) for s in range(Q)]
        for idx in word:
            e=J[idx]
            v=[(v[0]<<e[0][t])|(v[1]<<e[1][t])|(v[2]<<e[2][t])|(v[3]<<e[3][t])
               for t in range(Q)]
        if (v[start]>>(4*r))&1: return True
    return False
for r in (5,7,9):
    misses=[]
    for _ in range(15000):
        A,B,C=rng.choices(range(len(J)),k=3)
        w=[A,B]*((r-1)//2)+[C]
        if not unmarked_hit(w): misses.append((liftDs[A],liftDs[B],liftDs[C]))
    print("mod-4 unmarked lift test",r,"misses",len(misses),"of 15000; first",misses[:1])
```
