```python
from itertools import product
from math import comb

# For a fixed parity pattern p of the extra-type counts, attainable lengths
# form [lo,hi] in steps of two. At large binary weight, change the counts
# within p to hit a length within one of q; this makes every height work.
def partitions(n, top, k):
    if n == 0:
        yield ()
    elif k:
        for i in range(min(n, top), 0, -1):
            for tail in partitions(n-i, i, k-1):
                yield (i,) + tail

def emits(q,r,l,a,w):
    b = r+q-l-w
    return b >= 0 and b%2 == 0 and b//2 <= r-w and (-a-b//2)%q <= w

for q in (8,16,32):
    profiles = patterns = 0
    pivots = set()
    for c in partitions(2*q-1, 2*q-1, 5):
        profiles += 1
        for p in product((0,1), repeat=len(c)):
            lo = sum(p)
            hi = lo + 2*sum((v-i)//2 for v,i in zip(c,p))
            pivot = next(l for l in (q,q-1,q+1) if lo<=l<=hi and (l-lo)%2==0)
            pivots.add(pivot)
            patterns += 1
    small = large = 0
    for r in (2*q,4*q):
        for l in range(2*q):
            for a in range(q):
                w0 = l%2
                if emits(q,r,l,a,w0):
                    for w in range(w0,q-1,2):
                        assert emits(q,r,l,a,w)
                        small += 1
        for l in pivots:
            for w in range(q-1,r+1):
                if (l-w)%2==0:
                    for a in range(q):
                        assert emits(q,r,l,a,w)
                        large += 1
    print("q, multiplicity partitions, parity patterns, pivots, small/large lift checks:",
          q,profiles,patterns,sorted(pivots),small,large,flush=True)

# Exact one-bit DP, including all possible odd labels b=2a-1.
# Adding the first coordinate's core pair gives 2q+1 labels of two colors.
# Select an even number of each color and seek total b=q mod 2q.
q=8
M=2*q
mask=(1<<M)-1
def rot(x,i):
    return ((x<<i)|(x>>(M-i))) & mask
raw={1}
even=[]
for h in range(2*q+2):
    even.append({sum(((x>>(2*i))&1)<<i for i in range(q)) for x in raw})
    raw={x|rot(x,i) for x in raw for i in range(1,M,2)}
def reflect(y):
    return sum(((y>>((q//2-i)%q))&1)<<i for i in range(q))
pairs=fail=0
for h,X in enumerate(even):
    Y={reflect(y) for y in even[2*q+1-h]}
    pairs+=len(X)*len(Y)
    fail+=sum(not(x&y) for x in X for y in Y)
print("q8 unrestricted two-color DP: sumset pairs by split tested, failures",pairs,fail)
print("minimum even-sumset sizes for color sizes 0 through 17:",
      [min(x.bit_count() for x in X) for X in even])

# Scalable lower bound on the same sumset sizes. Pair labels within
# each residue class mod 4 in each color. Every divided pair sum is odd,
# so adding its translate grows any proper nonempty subset of C_q.
for q in (8,16,32,64):
    n=2*q+1
    minimum=2*q
    profiles=0
    for i in range(n+1):
        for j in range(n-i+1):
            x=min(q,1+i//2+j//2)
            for k in range(n-i-j+1):
                t=n-i-j-k
                y=min(q,1+k//2+t//2)
                minimum=min(minimum,x+y)
                profiles+=1
    assert profiles==comb(n+3,3) and minimum>q
    print("q, four-bin profiles, minimum combined guaranteed size:",q,profiles,minimum)
```
