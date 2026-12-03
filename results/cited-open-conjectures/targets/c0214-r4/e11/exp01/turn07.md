```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from time import monotonic

# Audit the two large cancellation records. The failed comparison last turn
# used 2^634 instead of the denominator printed by the split computation.
# Also perturb individual parts of each record: a small residual in the
# original shape does not imply a small residual of the same sign nearby.

def choose(n, k):
    if k < 0:
        return 0
    return comb(n, k) if n >= 0 else (-1)**k * comb(k-1-n, k)

@lru_cache(120000)
def paths(dx, dy):
    return comb(dx+dy, dx) if min(dx, dy) >= 0 else 0

def pf(A):
    A = [v[:] for v in A]
    n = len(A)
    if not n:
        return 1
    sign = prev = 1
    for k in range(0,n,2):
        j = next((i for i in range(k+1,n) if A[k][i]), None)
        if j is None:
            return 0
        if j != k+1:
            A[k+1],A[j] = A[j],A[k+1]
            for row in A:
                row[k+1],row[j] = row[j],row[k+1]
            sign = -sign
        pivot = A[k][k+1]
        if k+2 == n:
            return sign*pivot
        for i in range(k+2,n):
            for j in range(i+1,n):
                z = pivot*A[i][j]-A[k][i]*A[k+1][j]+A[k][j]*A[k+1][i]
                v,rem = divmod(z,prev)
                assert not rem
                A[i][j],A[j][i] = v,-v
        prev = pivot

def matrix(L,a,t,first):
    l,r = len(L),len(a)
    odd = (l-r)%2
    m = l+r+odd
    A = [[0]*m for _ in range(m)]
    J = range(first,l)
    for i,ai in enumerate(a):
        for j in J:
            v = paths(L[j]-ai,t-1+j-i)
            A[i][r+j],A[r+j][i] = v,-v
    tot = [0]*l
    for y in range(r,t+l-1):
        v = [0]*first + [paths(L[j]-1,t-1+j-y) for j in J]
        for j in J:
            for k in range(j+1,l):
                A[r+j][r+k] += tot[j]*v[k]-tot[k]*v[j]
        for j in J:
            tot[j] += v[j]
    for j in J:
        for k in range(j+1,l):
            A[r+k][r+j] = -A[r+j][r+k]
        if odd:
            A[r+j][-1],A[-1][r+j] = tot[j],-tot[j]
    return A,tot

def differences(v):
    h = []
    while v:
        h.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    while h and not h[-1]:
        h.pop()
    return tuple(h)

def strict_slope(L,a):
    n = sum(L)-sum(a)
    sign = (-1)**(len(a)*(len(a)-1)//2)
    P = [0] + [sign*pf(matrix(L,a,t,0)[0]) for t in range(1,n+1)]
    c = differences(P)
    assert len(c)==n+1 and c[0]==0 and c[1]==1 and min(c[1:])>0
    return sum(Q((-1)**(i-1)*v,i) for i,v in enumerate(c) if i), c[-1]

def connected(L,a):
    if len(a)>len(L):
        return False
    A = a+(0,)*(len(L)-len(a))
    ended = False
    for i,(l,v) in enumerate(zip(L,A)):
        if l<v or (l>v and (ended or (i and l<A[i-1]))):
            return False
        ended |= l==v
    return L[0]>A[0]

@lru_cache(None)
def pas(n):
    return tuple(comb(n,k) for k in range(n+1))

# Work in v=x-1. Specialize the lower-sink matrix to t=0 before
# restoring the marked top sink. Its entries are polynomial continuations:
# up to the last free height t+l-2, negative vertical distances of a
# lower path are in the zero range of its binomial polynomial.
#
# For free source height y, the upper/lower antisymmetric pairing has
# coefficient tot_j - 2*prefix_j(y) - path_j(y). At t=0 this equals
# -tot_j + binom(Lj+j-1-y,Lj) + binom(Lj+j-2-y,Lj).
# If y=r+z, the Newton transform of binom(A-z,b) is
# [s^b](1+s)^(A+1)/(1+xs). This avoids extrapolation from large t.
@lru_cache(15000)
def pairpoly(b,jr):
    return tuple((-1)**p * (2*choose(b+jr-2-p,b-p)
                             +choose(b+jr-2-p,b-p-1))
                 for p in range(b+1))

def density(L,a):
    l,r = len(L),len(a)
    w = L[0]
    if l-r<=1:
        while l>1 and r>=l and a[l-1]==L[l-1]:
            l-=1
        e = w-l-(a[l-1] if r>=l else 0)
        return (0,)*(l-1)+pas(e)
    A,tot = matrix(L,a,0,1)
    m = len(A)
    cof = [0]*m
    for i in range(m):
        if i==r:
            continue
        take = [j for j in range(m) if j not in (i,r)]
        cof[i] = (-1)**(r*(r-1)//2+i+r+1)*pf([[A[j][k] for k in take] for j in take])
    h = [0]*(2*w+1)
    for i,ai in enumerate(a):
        if cof[i]:
            for j,v in enumerate(pas(w-ai-1-i),i):
                h[j]+=cof[i]*v
    F = [0]*w
    F[0] = cof[-1] if (l-r)%2 else 0
    for j in range(1,l):
        c = cof[r+j]
        if c:
            F[0]-=c*tot[j]
            for i,v in enumerate(pairpoly(L[j],j-r)):
                F[i]+=c*v
    for i,f in enumerate(F):
        if f:
            for z,v in enumerate(pas(w-1-r),i+r):
                h[z]+=f*v
    while h and not h[-1]:
        h.pop()
    assert h
    return tuple(h)

def bern(h):
    B = [h[0]]
    for j in range(1,len(h)):
        B = [a+b for a,b in zip(B+[0],[0]+B)]
        B[0] += (-1)**j*h[j]
    return B

def moment(B):
    d=len(B)-1
    return sum(Q(b,(d+1)*comb(d,i)) for i,b in enumerate(B) if b)

def value(h,p,q):
    d=len(h)-1
    return Q(sum(v*(p-q)**j*q**(d-j) for j,v in enumerate(h)),q**d)

def parts(w):
    return [tuple(i+1 for i in reversed(range(w)) if s>>i&1) for s in range(1<<w)]

# For small cores compare the complete polynomial with the literal block
# recursion on integer u, with no pruning and no path formulas.
@lru_cache(None)
def literal(w,a,b):
    if w==1:
        return (1,)*25
    A,B = bool(a and a[0]==w-1),bool(b and b[0]==w-1)
    if A and not B:
        return (int(a[1:]==b),)*25
    from itertools import accumulate
    if A:
        V=literal(w-1,a[1:],b[1:])
        return (0,)+tuple(accumulate(-v for v in V[:-1]))
    if not B:
        return tuple(accumulate(literal(w-1,a,b)))
    row=[0]*25
    for c in parts(w-2):
        U=tuple(accumulate(literal(w-1,a,c)))
        V=(0,)+tuple(accumulate(literal(w-1,c,b[1:])))
        for j in range(25):
            row[j]-=U[j]*V[j]
    return tuple(row)

nc=0
for w in range(1,7):
    for b in parts(w-1):
        L=(w,)+b
        for a in parts(w-1):
            if connected(L,a):
                assert density(L,a)==differences(literal(w,a,b)),(L,a)
                nc+=1
print("complete-polynomial agreement with literal part split:",nc,"cores",flush=True)

seeds=(
    ((15,14,13,12,11,8,6,4,3,1),(11,9,7,6,2)),
    ((17,16,15,14,12,10,9,7,6,5,4,1),(12,10,9,8,7,6,3,2,1)),
    ((21,20,19,18,16,11,2,1),(16,14,13,6,2)),
    ((30,29,28,25,23,16,5,4,3),(23,18,17,11,10,2)),
    ((42,41,39,38,36,34,29,19,15,2,1),(39,36,35,34,33,29,19,14,1)),
    ((78,77,13,11,10,8,7,6,5,3,2,1),(12,11,8,7,6,5,2)),
    ((104,103,7,5,4,3,2,1),(5,3)),
    ((106,105,9,7,5,3,1),(8,5,2)),
    ((193,192,4,2,1),(65,2)),
)
expected=(
    Q(1139736902411164316289943753817637721262138509570891453655146694175946442052999188800565899917185,2**624),
    Q(103243,2**586),
)
for (L,a),v in zip(seeds[-2:],expected):
    h=density(L,a)
    B=bern(h)
    assert value(h,1,8)==v and min(B)>=0
    slope,cn=strict_slope(L,a)
    assert slope==moment(B)>0
    print("independent audit: width",L[0],"cells",sum(L)-sum(a),
          "H(1/8)",v,"strict-chain slope",slope,
          "density degree",len(B)-1,"nonzero Bernstein range",
          (next(i for i,b in enumerate(B) if b),max(i for i,b in enumerate(B) if b)),
          "maximal-chain count digits",len(str(cn)),flush=True)

def mutations(L,a):
    for outer in (False,True):
        s=set(L[2:] if outer else a)
        for old in [None]+sorted(s):
            t=s-{old}
            for new in [None]+[i for i in range(1,L[0]-1) if i not in s]:
                v=tuple(sorted(t|({new} if new else set()),reverse=True))
                pair=(L[:2]+v,a) if outer else (L,v)
                if len(pair[0])-len(pair[1])>=2 and connected(*pair):
                    yield pair

seen=set()
bywidth=Counter()
mixed=[]
negative=[]
most=None
start=monotonic()
for L0,a0 in seeds:
    for L,a in mutations(L0,a0):
        if (L,a) in seen:
            continue
        seen.add((L,a))
        h=density(L,a)
        B=bern(h)
        bywidth[L[0]]+=1
        if min(B)<0:
            mixed.append((L,a))
            for p,q in ((1,8),(1,4),(3,4),(7,8)):
                v=value(h,p,q)
                if v<0:
                    negative.append((L,a,p,q,v))
        if most is None or sum(L)-sum(a)>most[0]:
            most=(sum(L)-sum(a),L,a)
    if monotonic()-start>200:
        print("stopped after completing neighborhood of width",L0[0])
        break
print("distinct one-part neighbors including centers",sorted(bywidth.items()),
      "total",len(seen),"largest cell count and object",most)
print("mixed minimal-degree Bernstein vectors",len(mixed),mixed[:2],
      "negative full evaluations",negative[:2],flush=True)
```
