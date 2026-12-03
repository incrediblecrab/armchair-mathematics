```python
# Work in PSU6(2), the quotient of the first point stabilizer by its
# central involution. Compute its two actions on 693 commuting neighbors
# and on 1408 PAIRS of noncommuting neighbors. Do not count a fixed pair
# as a fixed point: the two lifts can interchange its members.
import itertools
from collections import Counter, deque
from fractions import Fraction as F
from math import prod
import numpy as np

M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
sq = np.array([0,1,3,2], dtype=np.uint8)
I = np.eye(6,dtype=np.uint8)
def mul(A,B):
    return np.bitwise_xor.reduce(M[A[:,:,None], B[None,:,:]], axis=1)
def adj(A):
    return sq[A.T]
def normrow(v):
    i = next(i for i,x in enumerate(v) if x)
    return M[v,sq[v[i]]]

V = np.array([v for v in itertools.product(range(4),repeat=6)
              if any(v) and next(x for x in v if x)==1 and
              sum(x!=0 for x in v)%2==0],dtype=np.uint8)
assert len(V)==693
bits = 4**np.arange(6)
codes = np.full(4096,-1,dtype=int)
for c in [1,2,3]:
    codes[M[c,V] @ bits] = np.arange(693)
def perm(A):
    return codes[mul(V,A.T) @ bits]
def reflection(v):
    v=np.array(v,dtype=np.uint8)
    return I ^ M[v[:,None],sq[v[None,:]]]
def conj_by(A,B):
    return mul(mul(B,A),adj(B))

# The 126 root lines of the reduction of the reflection group G34:
# 45 of weight 2, and 81 of weight 6 with coordinate product 1.
roots = np.where((np.count_nonzero(V,axis=1)==2) |
                 ((np.count_nonzero(V,axis=1)==6) &
                  (sum((V[:,i]==2).astype(int)+2*(V[:,i]==3)
                       for i in range(6))%3==0)))[0]
assert len(roots)==126
gens=[np.roll(I,1,axis=0), I[[1,0,2,3,4,5]],
      np.diag(np.array([2,3,1,1,1,1],dtype=np.uint8)),
      reflection([1,1,1,1,0,0])]
gens.extend(reflection([1,1,1,1,1,c]) for c in [1,2,3])
perms=[perm(A) for A in gens]
def key(v):
    return np.sort(v).astype(np.int16).tobytes()
seen={key(roots)}
todo=deque([roots])
while todo:
    r=todo.popleft()
    for p in perms:
        s=p[r]; k=key(s)
        if k not in seen:
            seen.add(k); todo.append(s)
    assert len(seen)<=1408
assert len(seen)==1408
blocks=np.stack([np.frombuffer(k,dtype=np.int16) for k in seen])
print("Projective orbit sizes:",len(V),len(blocks),flush=True)

# Unitary rational canonical types. Polynomials are low coefficient first.
def pmul(a,b):
    t=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            t[i+j]^=int(M[x,y])
    return tuple(t)
def divides(b,a):
    a=list(a)
    for i in range(len(a)-len(b),-1,-1):
        c=a[i+len(b)-1]
        for j,y in enumerate(b):
            a[i+j]^=int(M[c,y])
    return not any(a)
irrs=[]
for d in range(1,6):
    for c in itertools.product(range(4),repeat=d):
        h=c+(1,)
        if c[0] and not any(len(f)-1<=d//2 and divides(f,h) for f in irrs):
            irrs.append(h)
def star(h):
    return tuple(int(M[int(sq[c]),h[0]]) for c in reversed(h))
species=[]
for h in irrs:
    dual=star(h)
    if h<=dual:
        pair=(h,) if h==dual else (h,dual)
        d=(len(h)-1)*len(pair)
        if d<=6:
            species.append((pair,d))
def partitions(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest
def types(n,start=0):
    if not n:
        yield []
    for i in range(start,len(species)):
        pair,d=species[i]
        for k in range(1,n//d+1):
            for lam in partitions(k):
                for rest in types(n-d*k,i+1):
                    yield [(pair,d,lam)]+rest

def companion(h):
    n=len(h)-1
    A=np.zeros((n,n),dtype=np.uint8)
    A[1:,:-1]=np.eye(n-1,dtype=np.uint8)
    A[:,-1]=h[:-1]
    return A
def rep(typ):
    det=1; off=0; C=F(1); A=np.zeros_like(I)
    for pair,d,lam in typ:
        C*=2**(d*sum(sum(k>=i for k in lam)**2 for i in range(1,max(lam)+1)))
        for m in Counter(lam).values():
            for j in range(1,m+1):
                C*=1-F((-1)**(d*j),2**(d*j))
        for h in pair:
            for k in lam:
                power=(1,)
                for j in range(k):
                    power=pmul(power,h)
                det=int(M[det,power[0]])
                B=companion(power); n=len(B)
                A[off:off+n,off:off+n]=B; off+=n
    assert off==6 and C.denominator==1
    return det,A,C.numerator

herm=[]
for i in range(6):
    for j in range(i+1):
        for c in ([1] if i==j else [1,2]):
            J=np.zeros_like(I); J[i,j]=c; J[j,i]=sq[c]; herm.append(J)
rng=np.random.default_rng(1408)
def unitary_model(A):
    basis={}; null=[]
    for i,J in enumerate(herm):
        y=int.from_bytes((mul(mul(adj(A),J),A)^J).tobytes(),"little")
        v=1<<i
        while y and y.bit_length() in basis:
            yy,vv=basis[y.bit_length()]; y^=yy; v^=vv
        if y:
            basis[y.bit_length()]=(y,v)
        else:
            null.append(np.bitwise_xor.reduce([herm[j] for j in range(36) if v>>j&1]))
    for _ in range(2048):
        mask=rng.integers(0,2,size=len(null))
        if not any(mask): continue
        J=np.bitwise_xor.reduce([v for v,m in zip(null,mask) if m])
        B=I.copy()
        for i in range(6):
            gram=mul(mul(adj(B),J),B)
            k=next((k for k in range(i,6) if gram[k,k]),None)
            if k is None:
                nz=np.argwhere(np.triu(gram[i:,i:],1))
                if not len(nz): break
                x,y=map(lambda z:int(z)+i,nz[0])
                for c in (1,2):
                    t=M[c,gram[x,y]]
                    if t!=sq[t]:
                        B[:,x]^=M[c,B[:,y]]; break
                k=x
            B[:,[i,k]]=B[:,[k,i]]
            coeff=mul(mul(adj(B[:,i:i+1]),J),B[:,i+1:])[0]
            B[:,i+1:]^=M[B[:,i,None],coeff[None,:]]
        else:
            assert np.array_equal(mul(mul(adj(B),J),B),I)
            U=mul(mul(adj(B),J),mul(A,B))
            assert np.array_equal(mul(adj(U),U),I)
            return U
    raise RuntimeError("no nondegenerate invariant form found")

mass=Counter(); outer=np.diag(np.array([2,1,1,1,1,1],dtype=np.uint8))
for typ in types(6):
    det,A,C=rep(typ)
    if det!=1: continue
    U=unitary_model(A)
    # A U6-class of determinant 1 has weight 3/C in SU6.
    # Averaging the three determinant cosets handles splitting in SU6.
    for j in range(3):
        p=perm(U)
        a=int(np.sum(p==np.arange(693)))
        b=int(np.sum(np.all(np.sort(p[blocks],axis=1)==blocks,axis=1)))
        mass[a,b]+=F(1,C)
        U=conj_by(U,outer)
assert sum(mass.values())==1
assert sum(a*w for (a,b),w in mass.items())==sum(b*w for (a,b),w in mass.items())==1
print("Joint distribution (fixed neighbors, fixed pairs, number in PSU6(2)):")
for (a,b),w in sorted(mass.items()):
    count=w*9196830720
    assert count.denominator==1
    print(a,b,int(count))
# For a lift h let s of the b fixed pairs be fixed pointwise.
# Its two lift fixed counts in Fi22 are 1+a+2s and 1+a+2(b-s).
# Convexity bounds the average reciprocal by its endpoint value.
lower=1-sum(w*(F(1,1+a)+F(1,1+a+2*b))/2 for (a,b),w in mass.items())
upper=1-sum(w*(F(1,1+a+2*(b//2))+F(1,1+a+2*((b+1)//2)))/2
            for (a,b),w in mass.items())
print("Fi22 delta bounds from lift pairs:",lower,upper,
      "lower minus threshold:",lower-F(89,325))
```
