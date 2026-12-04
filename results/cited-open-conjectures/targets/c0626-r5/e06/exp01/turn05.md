```python
from itertools import permutations, product, combinations
from math import comb, prod
import numpy as np

# Test the existential reading of "just one light type": can all three
# distinct light types in a single 635-term placement fail individually?
E = [tuple(int(i==j) for j in range(5)) for i in range(5)]
O = (0,)*5
A = [O,*E,(7,0,0,1,1),(0,7,0,1,1),(0,0,7,1,1)]
cap = (4,7,7,7,7,7,7,7,7)
mult = (38,63,63,63,63,63,63,63,63,31,31,31)
assert sum(mult)==635 and tuple(m//8 for m in mult)==(*cap,3,3,3)

dp = np.zeros((41,8,8,8,8,8),dtype=bool)
dp[(0,)*6] = True
for a,c in zip(A,cap):
    for _ in range(c):
        dp[1:] |= np.roll(dp[:-1],a,axis=(1,2,3,4,5))
assert not dp[(8,*O)] and not dp[(40,*O)]
V = np.indices((8,)*5).reshape(5,-1)
live = np.ones(V.shape[1],dtype=bool)
for z in (1,2,3):
    u = tuple((-z*V)%8)
    live &= ~(dp[(8-z,*u)]|dp[(40-z,*u)])
holes = {tuple(map(int,v)) for v in V[:,live].T}
print("Single-label holes for the specified 4-template heavy lift:",len(holes))

def parity(v):
    return tuple(x%2 for x in v)
H = set(map(parity,A))
def weight(v):
    return sum(min(x,8-x) for x in v)
def sym(v):
    return tuple(sorted({(*p,*v[3:]) for p in permutations(v[:3])}))
orbits = {sym(v) for v in holes}
shortlist = [L for L in orbits if len(L)==3 and set(L)<=holes
             and len(set(map(parity,L))-H)==3]
if not shortlist:
    # Search all small triples, without requiring coordinate symmetry.
    short = sorted((v for v in holes if parity(v) not in H),key=lambda v:(weight(v),v))[:120]
    shortlist = [L for L in combinations(short,3) if len(set(map(parity,L)))==3]
if not shortlist:
    # Distinct formal types are allowed to have the same parity.
    nonheavy = sorted(holes-set(A),key=lambda v:(weight(v),v))
    shortlist = [tuple(nonheavy[:3])] if len(nonheavy)>=3 else []
assert shortlist, "No three distinct residues for this particular representative"

def mixed40(L):
    for z in sorted(product(range(4),repeat=3),key=lambda z:(sum(z),z)):
        if sum(x>0 for x in z)<2:
            continue
        target = tuple(-sum(k*w[j] for k,w in zip(z,L))%8 for j in range(5))
        if dp[(40-sum(z),*target)]:
            return z

L = min(shortlist,key=lambda L:(sum(map(weight,L)),L))
print("three light labels:",L,"distinct new parities:",len(set(map(parity,L))-H))
def exact(K,lights,caps,just_witness=False):
    labels = A[6:]+list(lights)
    extra_caps = (*cap[6:],*caps)
    total = 0
    for ns in product(*(range(c+1) for c in extra_caps)):
        t = tuple((-sum(c*w[j] for c,w in zip(ns,labels)))%8 for j in range(5))
        b0 = K-sum(ns)-sum(t)
        if not (0<=b0<=cap[0] and all(x<=c for x,c in zip(t,cap[1:6]))):
            continue
        counts = (b0,*t,*ns)
        if just_witness:
            return counts
        total += prod(comb(c,k) for c,k in zip((*cap,*caps),counts))
    return None if just_witness else total
for v in L:
    counts = tuple(exact(K,[v],[3]) for K in (8,40))
    assert counts==(0,0)
    print("light",v,"indexed (N8,N40) =",counts)
z = mixed40(L)
if z is not None:
    w = exact(40,L,z,True)
    assert w and sum(w)==40 and all(k<=c for k,c in zip(w,(*cap,3,3,3)))
    assert all(sum(k*p[j] for k,p in zip(w,A+list(L)))%8==0 for j in range(5))
    print("40-packet witness with mixed lights, in heavy then light order:",w)
    print("320 original term counts:",tuple(8*n for n in w))
else:
    print("No mixed-light 40-packet witness for this triple; no inference about N320.")
```
