```python
from itertools import permutations, product
from collections import Counter
from math import lcm
from time import monotonic
import numpy as np

# Arbitrary three-state permutation prefix, then TWO fresh bits with an
# arbitrary sign table on the 3 x 4 possibilities. The suffix need not
# act by permutations, and may first store (state, first suffix bit).
#
# Normalize every false transition to I by relabeling subsequent states.
# A 3-cycle and its inverse are equivalent by an input flip followed by
# relabeling. A consecutive run of one transposition is a single parity
# input: a nontrivial run has zero singletons on its original bits, and
# a supported mask of the reduced gate lifts by substituting the entire
# run. Thus assign weight zero to the parity input when lifting a bound.
trans = [(1,0,2),(2,1,0),(0,2,1),(1,2,0)]
def step(R,j):
    Y=R[:,trans[j]]
    return np.concatenate((R+Y,R[:1]-Y[:1]),axis=0)

# High-length certificate. Write m for the centered normalized mass,
# and v_i for normalized singleton rows. Units of norm are ||e0-u||,
# where u=(1/3,1/3,1/3). Let k=||m||/||e0-u||, g=sum ||v_i||/||e0-u||.
# Each normalized difference has norm <=1. Each pair of consecutive
# averages in a reduced word has norm <=1/2 on zero-total rows:
# a 3-cycle average has norm 1/2; distinct transposition averages
# project onto lines meeting at cosine +/-1/2.
# Thus after a pair, k'<=k/2 and g'<=g/2+2k; after a single step,
# k'<=k, g'<=g+k. At each state |m_j|<=(2/3)k and
# sum |v_ij|<=(2/3)g. The test 4g+2k<=1 gives sum |v_ij|<=mass_j/2.
# The stronger k<=1/16, 4g+6k<=1 is invariant under PAIRS and implies
# the first test also after ONE step, hence prunes all descendants.
def subtree(R,den):
    # For any zero-total 3-vector z, ||z||^2 <= 2 max|z_j|^2, so
    # ||z||/||e0-u|| <= sqrt(3) max|z_j| <= (7/4) max|z_j|.
    a=int(np.abs(3*R[0]-den).max())
    c=int(np.abs(R[1:]).max(axis=1).sum())
    # k<=7a/(12 den), g<=7c/(4 den).
    return 112*a<=12*den and 14*c+7*a<=2*den

# Why the half-mass test suffices: assign zero weights to inactive
# singleton indices. Every other singleton weight is <= sqrt(M), where
# M is the largest supported squared cost. Each supported suffix mask
# of a reachable state's table extends to a supported mask of the whole
# gate (Fourier-expand the nonzero suffix-coefficient function of x).
# A two-bit table has either mean 0 (parity or dictator), |mean|=1
# (constant), or |mean|=1/2 with both singleton magnitudes 1/2 and
# the full pair supported. The normalized tail gain on a state is thus
# <=1, 0, or 1/sqrt(2), respectively. Add |mean|/2 for prefix gain:
# these budgets are all <=1, since 1/sqrt(2)+1/4<1.
codes=[]
for cells in product(range(16),repeat=3):
    key=min(tuple(sum((((x>>(i^fl))&1)^neg)<<i for i in range(4)) for x in cells)
            for fl in range(4) for neg in range(2))
    if cells==key:
        codes.append(cells)
H=np.array([[(-1)**((i&j).bit_count()) for i in range(4)] for j in range(4)])
T=(1-2*((np.array(codes)[:,:,None]>>np.arange(4))&1)) @ H
print("readout representatives",len(T),flush=True)

def spectrum(seq):
    R=np.array([[1,0,0]],dtype=np.int64)
    for j in seq:
        Y=R[:,trans[j]]
        R=np.concatenate((R+Y,R-Y),axis=0)
    return R

def certify(a,den,supp):
    act=[i for i,x in enumerate(a) if x]
    mask=sum(1<<i for i in act)
    if any((m&mask)==mask for m in supp):
        assert sum(x*x for x in a)<=den*den
        return "common",1,None
    maximal=[]
    for m in sorted(set(m&mask for m in supp),key=int.bit_count,reverse=True):
        if not any((m&t)==m for t in maximal): maximal.append(m)
    V=[tuple((m>>i)&1 for i in act) for m in maximal]
    c=[0]*len(act)
    A=[a[i] for i in act]
    for h in range(301):
        if min(c)>0:
            L=lcm(*c)
            r=[g*(L//k) for g,k in zip(A,c)]
            Z=sum(x*y for x,y in zip(A,r))
            if h*Z<=den*den*L:
                return "mix",h,None
            w=[x*x for x in r]
        else:
            r=None
            w=[g*g if not k else 0 for g,k in zip(A,c)]
        def cost(v): return sum(t for t,x in zip(w,v) if x)
        v=max(V,key=cost)
        if r is not None and Z*Z>den*den*cost(v):
            return "STRICT HIT",h,(act,r,Z,cost(v))
        c=[x+y for x,y in zip(c,v)]
    return "unresolved",300,None

def search():
    # For n>=14, k<=2^-floor(n/2), g<=n*2^(1-floor(n/2))
    # (one pair may be damaged). The half-mass test holds since
    # 8n+2 <= 2^floor(n/2), first at 14 and 15 and then by induction.
    assert all(8*n+2<=2**(n//2) for n in (14,15))
    cur=[((),np.array([[1,0,0]],dtype=np.int64))]
    deadline=monotonic()+253
    for n in range(14):
        den=1<<n
        tot=4*den
        stats=Counter()
        nxt=[]
        worst=None
        for seq,R in cur:
            if monotonic()>deadline:
                print("TIME LIMIT at n",n,dict(stats),flush=True)
                return
            stats["visited"]+=1
            if subtree(R,den):
                stats["all descendants"]+=1
                continue
            if n<13:
                for j in range(4):
                    if seq and j<3 and j==seq[-1]: continue
                    nxt.append((seq+(j,),step(R,j)))
            if np.all(2*np.abs(R[1:]).sum(axis=0)<=R[0]):
                stats["pointwise"]+=1
                continue
            A0=np.abs(T[:,:,0] @ R[1:].T)
            A1=np.abs(T[:,:,1] @ R[0])
            A2=np.abs(T[:,:,2] @ R[0])
            slack=tot-A0.sum(axis=1)
            pair=np.any((T[:,:,3]!=0)&(R[0]!=0),axis=1)
            safe=(slack>=0)&np.where(pair,slack**2>=A1*A1+A2*A2,slack>=A1+A2)
            stats["separate blocks"]+=int(safe.sum())
            ids=np.flatnonzero(~safe)
            if not len(ids): continue
            S=spectrum(seq)
            assert np.array_equal(S[1<<np.arange(n)],R[1:])
            coeff=S @ T[ids]
            for z,j in enumerate(ids):
                xs,us=np.nonzero(coeff[z])
                supp=[int(x)+(int(u)<<n) for x,u in zip(xs,us)]
                a=tuple(map(int,A0[j]))+(int(A1[j]),int(A2[j]))
                tag,h,extra=certify(a,tot,supp)
                stats[tag]+=1
                if extra or tag=="unresolved":
                    print(tag,n,seq,codes[j],a,tot,extra,flush=True)
                    return
                if tag=="mix" and (worst is None or h>worst[0]):
                    worst=(h,seq,codes[j],a,tot)
        print("n",n,dict(stats),"hardest mixture",worst,flush=True)
        cur=nxt
        if not cur: break
    print("COMPLETE: arbitrary three-state permutation prefix, arbitrary two-bit"
          " suffix readout, all lengths and all real weights",flush=True)
search()
```
