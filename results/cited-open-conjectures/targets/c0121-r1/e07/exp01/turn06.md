```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from random import Random
from time import monotonic
import numpy as np

# Test an all-powers support criterion for these same 32 clusters.
# A_i=3i, u_i=3i+1, v_i=3i+2. There are n_i projected chords from
# wing i to i+1, including m_i marked ones starting at v_i instead of
# u_i. The central chord has multiplicity c and starts on parity d.
#
# Fix K_i = total left projections at wing i. Require at least b_i
# marked right projections. Write L_i for left projections of the n_i
# outgoing chords, U_i for L_i plus the central left projections there.
# Then Y_{i-1}=K_i-U_i is the number of LL chords from i-1. Thus
# 0<=Y_{i-1}<=L_{i-1}, L_i<=n_i-b_i, U_i<=K_i. For fixed K,b it
# suffices to take the simultaneous maxima
#   L_i=min(K_i,n_i-b_i), U_i=min(K_i,L_i+c*[i%2==d]).
# Test every h (projected core x_0 exponent) against independent Ptolemy.

T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11))
zero=(0,)*9
def arc(a,b): return tuple(sorted((a%12,b%12)))
def cross(e,t): return e[0]<t[0]<e[1]<t[1] or t[0]<e[0]<t[1]<e[1]
def conv(A,B):
    C=Counter()
    for x,v in A.items():
        for y,w in B.items(): C[tuple(a+b for a,b in zip(x,y))]+=v*w
    return C
@cache
def P(t):
    a,b=t
    if b-a in (1,11): return {zero:1}
    if t in T: return {tuple(int(t==s) for s in T):1}
    e=next(e for e in T if cross(e,t)); c,d=e
    C=conv(P(arc(a,c)),P(arc(b,d)))
    C.update(conv(P(arc(a,d)),P(arc(b,c))))
    i=T.index(e)
    return {x[:i]+(x[i]-1,)+x[i+1:]:v for x,v in C.items()}

def divide(A,i):
    lines=defaultdict(dict)
    for x,v in A.items(): lines[x[:i]+x[i+1:]][x[i]]=v
    B={}
    for s,r in lines.items():
        prev=0
        for q in range(min(r),max(r)+1):
            prev=r.get(q,0)-prev
            assert prev>=0
            if prev: B[s[:i]+(q,)+s[i:]]=prev
        assert prev==0
    return B

@cache
def factor(t,deg,offset):
    G=defaultdict(dict)
    for x,v in P(t).items(): G[x[5:]][x[:5]]=v
    out=set()
    for w,A in G.items():
        # Remove (1+x_i) from each negative single-factor wing power.
        # Positive powers count marked right projections. Nothing else
        # can contribute positively to that wing's exponent.
        assert all(abs(s)<=1 for s in w)
        for i,s in enumerate(w):
            if s==-1: A=divide(A,i)
        K=tuple(a-b for a,b in zip(offset,w))
        assert all(0<=a<=b for a,b in zip(K,deg))
        b=tuple(int(s>0) for s in w)
        for x,v in A.items():
            h=x[0]+deg[0]
            assert v>0 and h in (0,1)
            out.add((K+b,h))
    return tuple(sorted(out))

Z=(0,)*4
def unit(i): return tuple(int(k==i) for k in range(4))
def ends(i,j): return tuple(int(k in (i,j)) for k in range(4))
def factors(d,mask,s,c,p):
    F=[]
    for i in range(4):
        e=ends(i,(i+1)%4)
        F.extend([factor(arc(3*i+1,3*i+4),e,Z)]*s[i])
        if mask>>i&1:
            F.extend([factor(arc(3*i+2,3*i+4),e,unit(i))]*p[i])
        else:
            F.extend([factor(arc(3*i+1,3*i+3),Z,tuple(-v for v in unit(i)))]*p[i])
    return F+[factor(arc(3*d+1,3*d+7),ends(d,d+2),Z)]*c

def ptolemy(F):
    A=np.ones((1,)*8,dtype=np.uint64)
    for f in F:
        shape=tuple(a+max(k[i] for k,h in f) for i,a in enumerate(A.shape))
        B=np.zeros(shape,dtype=np.uint64)
        for k,h in f:
            sl=tuple(slice(v,v+a) for v,a in zip(k,A.shape))
            B[sl]|=A<<np.uint64(h)
        A=B
    # Change exact marked right counts to lower bounds.
    for i in range(4,8):
        if A.shape[i]>1:
            A=np.flip(np.bitwise_or.accumulate(np.flip(A,axis=i),axis=i),axis=i)
    return A

def check(d,mask,s,c,p):
    m=tuple(p[i] if mask>>i&1 else 0 for i in range(4))
    n=tuple(a+b for a,b in zip(s,m))
    D=tuple(n[i]+n[i-1]+c*(i%2==d) for i in range(4))
    A=ptolemy(factors(d,mask,s,c,p))
    assert A.shape==tuple(t+1 for t in D+m)
    assert sum(n)+c<62
    axes=np.ogrid[tuple(slice(0,t) for t in A.shape)]
    K=axes[:4]; b=axes[4:]
    L=[np.minimum(K[i],n[i]-b[i]) for i in range(4)]
    U=[np.minimum(K[i],L[i]+c*(i%2==d)) for i in range(4)]
    valid=np.ones(A.shape,dtype=bool)
    for i in range(4): valid &= K[i]<=U[i]+L[i-1]
    a=K[1]+n[3]; v=a-K[0]-K[2]
    # Choose the maximum possible central LL count. For d=0 this
    # maximizes the upper endpoint without moving the lower one; for
    # d=1 it minimizes the lower without moving the upper. Expanding
    # p39=(x0*x2+x1*x3)/z then attains EVERY integer between endpoints.
    if d==0:
        lo=a-L[1]-L[3]
        hi=v+c+np.minimum(U[0]+L[2],L[0]+U[2])
    else:
        lo=a-np.minimum(U[1]+L[3],L[1]+U[3])
        hi=v+L[0]+L[2]
    valid &= lo<=hi
    one=np.uint64(1)
    bits=(one<<np.clip(hi+1,0,62).astype(np.uint64))-(one<<np.clip(lo,0,62).astype(np.uint64))
    pred=np.where(valid,bits,np.uint64(0))
    if not np.array_equal(A,pred):
        ix=tuple(int(x[0]) for x in np.nonzero(A!=pred))
        raise AssertionError((d,mask,s,c,p,ix,int(A[ix]),int(pred[ix])))
    return A.size,int(np.count_nonzero(A))

# For ACTUAL Laurent exponents, let t_i=alpha_i-off_i-(-1)^i*h.
# With unmarked peripheral multiplicities u_i, 0<=t_i<=K_i+u_i
# and b_i=max(0,t_i-K_i-u_i+m_i). Each L_i and U_i above is then
# a minimum of integer affine functions of (q,h), all with h slope
# 0 or (-1)^i. In the feasibility inequalities the h coefficients
# after distributing minima are only -1,0,1: adjacent L,U have
# opposite slopes; the same-parity pairs are compared to +/-h.
# Thus integer elimination of h cannot create holes in q.

rng=Random(60192)
jobs=[]
for d,mask in product(range(2),range(16)):
    for a,b,c in permutations((1,2,4,8),3):
        jobs.append((d,mask,(1,a,1,b),c,(1,1,1,1)))
rng.shuffle(jobs)
extra=[(d,m,(2,4,1,2),3,(2,2,2,2)) for d,m in product(range(2),range(16))]
extra += [(d,m,(1,3,2,5),4,(3,1,4,2)) for d,m in product(range(2),(5,7,10,13,15))]
rng.shuffle(extra)
stats=Counter(); start=monotonic()
for d,m,s,c,p in extra+jobs:
    if monotonic()-start>235: break
    tests,nonempty=check(d,m,s,c,p)
    stats["monomials"]+=1
    stats["raised peripheral power cases"]+=max(p)>1
    stats["complete K,b tables compared"]+=tests
    stats["nonempty K,b intervals"]+=nonempty
print("Ptolemy versus simultaneous-maxima h-support:",dict(stats))
print("All compared bitsets identical, including empty fibers and both endpoints.")
```
