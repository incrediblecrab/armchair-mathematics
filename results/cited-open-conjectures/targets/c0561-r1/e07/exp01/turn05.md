```python
# Pinned feasibility bound for arbitrary labeled H, not just block-invariant H.
# On a random 9-cycle restrict H to its nonempty proper cyclic intervals.
# Enumerate these local antichains exactly, including the constraints from both
# pinned witnesses even when one or both witnesses are not cyclic intervals.
from fractions import Fraction
from math import comb
from collections import Counter
import numpy as np

N = 9
ALL = 511
X = 15
arcs = [sum(1 << ((i+j) % N) for j in range(k))
        for k in range(1, N) for i in range(N)]
idx = {a:i for i,a in enumerate(arcs)}
assert len(idx) == 72
def comparable(a,b):
    return (a&b) in (a,b)
inc = [sum(1<<j for j,b in enumerate(arcs) if not comparable(a,b))
       for a in arcs]
wt = [comb(9,a.bit_count()) for a in arcs]
own = [1 << (idx[a] % 9) if a.bit_count()==4 else
       1 << (idx[ALL^a] % 9) if a.bit_count()==5 else 0 for a in arcs]

# S=sum C(9,|a|) over selected arcs; u counts unowned four-arcs.
# E S=9|H|; E u=9 U/126, where U counts all unowned four-sets
# (shattered or not). Neither the empty nor the full mask can occur with pins.
families = []
costs = []
hist = Counter()
ratio = None
def visit(rem, f, S, owners):
    global ratio
    u = 9-owners.bit_count()
    deficit = 1134-S
    cost = deficit-21*u
    hist[cost] += 1
    if u and (ratio is None or deficit*ratio.denominator < ratio.numerator*u):
        ratio=Fraction(deficit,u)
    families.append(f)
    costs.append(cost)
    while rem:
        bit=rem&-rem
        rem-=bit
        j=bit.bit_length()-1
        visit(rem&inc[j], f|bit, S+wt[j], owners|own[j])
visit((1<<72)-1,0,0,0)
assert min(hist)==0
print("circular antichains",len(costs),"least five costs",sorted(hist.items())[:5],
      "min (1134-S)/u",ratio,
      "universal scale-252 deficit coefficient for U",2*ratio,flush=True)

order=np.argsort(np.asarray(costs),kind="stable")
costs=np.asarray(costs,dtype=np.int16)[order]
lo=np.array([f&((1<<64)-1) for f in families],np.uint64)[order]
hi=np.array([f>>64 for f in families],np.uint64)[order]
def packed(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
# An arc comparable to a pin cannot occur unless it IS the pin.
# A pin which is an arc must occur.
eligible=[]
for p in range(512):
    ban=sum(1<<j for j,a in enumerate(arcs) if a!=p and comparable(a,p))
    ok=(lo & np.uint64(ban&((1<<64)-1)))==0
    ok&=(hi & np.uint64(ban>>64))==0
    if p in idx:
        j=idx[p]
        ok&=((lo if j<64 else hi)&np.uint64(1<<(j if j<64 else j-64)))!=0
    eligible.append(packed(ok))

# Distinct pin types up to permutations fixing X: A=X union a, B=b,
# with a,b in the five-element complement. b is not contained in a.
reps={}
for a in range(512):
    if a&X or not a: continue
    for b in range(1,512):
        if b&X or b==ALL^X or b&a==b: continue
        reps.setdefault((a.bit_count(),b.bit_count(),(a&b).bit_count()),(X|a,b))

ranks=[[v for v in range(512) if v.bit_count()==k] for k in range(10)]
bounds={}
for (i,j,c),(A,B) in sorted(reps.items()):
    # Over random cyclic orders the images of A,B are uniform among all
    # ordered pairs with the same three cardinalities. Group rotations of
    # the first image to reduce the exact summation.
    aorb={}
    for a in ranks[4+i]:
        canon=min(((a<<s)|(a>>(9-s)))&511 for s in range(9))
        aorb[canon]=aorb.get(canon,0)+1
    total=cnt=0
    for a,mul in aorb.items():
        ea=eligible[a]
        for b in ranks[j]:
            if (a&b).bit_count()!=c: continue
            poss=ea&eligible[b]
            assert poss
            val=int(costs[(poss&-poss).bit_length()-1])
            total+=mul*val
            cnt+=mul
    assert cnt==comb(9,4+i)*comb(4+i,c)*comb(5-i,j-c)
    # 28 E(cost) = 31752 - 252|H| - 42 U.
    bounds[i,j,c]=Fraction(28*total,cnt)
print("pin branches",len(bounds),"integer-ceiling lower bounds on 31752-252|H|-42U:")
for k,q in bounds.items():
    print(k,-(-q.numerator//q.denominator),str(q))
print("least pinned bound",min(bounds.values()),
      "all-h4-shattered branches certified infeasible",
      sum(v>0 for v in bounds.values()),"/",len(bounds))
# More generally, if M=sum_j w_j(C(9,j)-h_j), target score is at most
# M-42(U-b)-ceil(bound). The pinned bounds are unconditional; a positive
# missing-rank allowance that exceeds them is NOT an infeasibility certificate.
```
