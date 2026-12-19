```python
from itertools import permutations
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial

# Uniform four-layer test. Shift the entire layer and the layer minus Y in
# parallel. Their difference stays a singleton; its path can be tracked without
# storing the punctured layer. Use a fixed order and vary Y by symmetry.
N=511
pc=int.bit_count
L={x for x in range(512) if pc(x)==4}
def shift(A,i):
    b=1<<i
    return {x^b if x&b and x^b not in A else x for x in A}

def pivots(order):
    A=L.copy()
    p={y:y for y in L}
    for i in order:
        bit=1<<i
        # Both endpoints present: deleting either one removes the upper output.
        # Only one endpoint present: deleting it removes the lower output.
        p={y:((x|bit) if x^bit in A else (x&~bit)) for y,x in p.items()}
        A=shift(A,i)
    return A,p

A,p=pivots(range(9))
ballot={x for x in range(512)
        if all(2*pc(x&((1<<j)-1))<=j for j in range(1,10))}
assert A==ballot
for y in L:
    H=L-{y}
    for i in range(9): H=shift(H,i)
    assert H==A-{p[y]}
print("one-hole pivot histogram (size, intersection with hole):",
      sorted(Counter((pc(x),pc(x&y)) for y,x in p.items()).items()))

# If X is shattered and has a disjoint absent Y, every subset of X is shattered.
# Whenever the lost pivot for Y lies in X, it is therefore ballot, shattered,
# and absent from the shifted H. Count such guaranteed slack for **arbitrary**
# H contained in the four-layer. A pivot of rank s can be charged by at most
# C(9-s,4-s) marked X, independently of the selected holes.
pairs=[(y,x) for y in L for x in L if not x&y]
counts=Counter(pc(p[y]) for y,x in pairs if p[y]&~x==0)
val=252*sum(F(n,len(pairs)*comb(9-s,4-s)) for s,n in counts.items())
print("uniform pointwise t certificate:",sorted(counts.items()),
      "out of",len(pairs),"coefficient",val)

# Stronger conditional closure: in a uniform family a marked X is itself a
# member, hence all its subsets are shattered. If we name witnesses for the
# other 15 traces, their subsets need not be shattered, so do not count them.
# Instead take multiple missing neighbors around a single marked X. The lost
# pivots for distinct holes can coincide; deduplicate before charging.
X=15
Ys=[y for y in L if not y&X]
# Enumerate all (X, unordered selection of j disjoint holes) with fixed order.
# Removing all j holes can lose extra pivots not visible one hole at a time.
from itertools import combinations
def loss(holes):
    H=L-set(holes)
    for i in range(9): H=shift(H,i)
    return A-H
for j in range(1,5):  # five missing disjoint neighbors precludes shattering X
    hist=Counter()
    num=0
    for x in sorted(L):
        yy=[y for y in L if not y&x]
        for holes in combinations(yy,j):
            num+=1
            for z in loss(holes):
                if z&~x==0: hist[pc(z)]+=1
    cf=252*sum(F(n,num*comb(9-s,4-s)) for s,n in hist.items())
    print("uniform conditional bound: at least",j,"absent neighbors;",
          "rooted configurations",num,"pivot counts",sorted(hist.items()),
          "coefficient per marked X",cf)
```
