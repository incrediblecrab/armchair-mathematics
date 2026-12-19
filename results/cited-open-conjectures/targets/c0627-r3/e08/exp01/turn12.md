```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache, reduce
from operator import xor
from math import comb
from collections import Counter
import numpy as np

# The three thick exceptions from turn 11 actually need no packing:
# 11 distinct divided labels of affine rank 4 absorb ANY target in
# their direction space using 3..8 pairs, after translating the labels
# into that space. Normalize a frame and check every extension.
frame = (0, 1, 2, 4, 8)
hist = Counter()
for extra in combinations(sorted(set(range(16))-set(frame)), 6):
    B = frame + extra
    hist[tuple(len({reduce(xor, e, 0) for e in combinations(B, j)})
               for j in range(3, 9))] += 1
assert hist == {(16,)*6: comb(11, 6)}
print("11-label frame extensions, layer sizes 3..8:", dict(hist))
# In C4^2 x C2^4 mark length in C2. D=12. Start with any 23 of the
# 24 leftovers; delete marked zero sums until at most 11 terms remain.
# Their union has even length 12..22 and has divided sum in H.
# Completing to 28 takes precisely 3..8 whole pairs.

# Thin cuts from turn 11. Omit a<=2 minority singletons, keeping ALL
# whole pairs. Translate the majority to even last coordinate. Encode
# each majority singleton by y=(first five parity bits,last coordinate/2).
# The first five bits alone distinguish all b=n-a majority sites.
# H=span(B-B) has dimension d in these first five bits.
#
# Find 5-s double switches in the majority, s=min(d,(m-1)//2).
# The first 5-d must span the first-five quotient modulo H. Require
# matching differences in all SIX y bits: the double switch will then
# preserve y, regardless of its orientation. Reserve a frame of y first.

def thin_test(m, d, a):
    n = 46-2*m
    b = n-a
    if b > 32:
        return None
    s = min(d, (m-1)//2)
    c, t = 5-d, 5-s
    N, cap = 1 << c, 1 << d
    assert b > 16 and c <= t and m >= 2*s+1

    def extend(span, x):
        return span | sum(1 << (u^x) for u in range(N) if span >> u & 1)

    @lru_cache(None)
    def gadgets(p, span):
        if span == (1 << N)-1:
            return True
        for v in range(1, N):
            if span >> v & 1:
                continue
            es = [(i,i^v) for i in range(N) if i < (i^v) and p[i]*p[i^v]]
            # For a prescribed projected difference there are 2^d
            # first-five lifts, each with two possible sixth y bits.
            for k in range(1, len(es)+1):
                for allowed in combinations(es, k):
                    if sum(p[x]*p[y] for x,y in allowed) <= 2*cap:
                        continue
                    good = True
                    for i,(x,y) in enumerate(allowed):
                        for u,w in allowed[i:]:
                            if x == u and min(p[x],p[y]) < 2:
                                continue
                            q = list(p)
                            for z in (x,y,u,w):
                                q[z] -= 1
                            if not gadgets(tuple(q), extend(span,v)):
                                good = False
                                break
                        if not good:
                            break
                    if good:
                        return True
        return False

    def reserve(p):
        origin = 0  # sorted descending; all geometries equivalent for c<=2
        def visit(i,h,span,left):
            if i == N or not p[i]:
                return gadgets(tuple(left),1)
            k = p[i]
            v = i ^ origin
            inc = int(i == 0 or not (span >> v & 1))
            # The kernel in y-space has dimension d+1. The occupied
            # sites of this column alone require >=ceil(log2 k)
            # kernel dimensions. Test ALL possible frame charges.
            for hh in range(max(h,(k-1).bit_length()), min(d+1,h+k-inc)+1):
                left[i] = k-inc-(hh-h)
                if not visit(i+1,hh,extend(span,v),left):
                    left[i] = k
                    return False
            left[i] = k
            return True
        return visit(0,0,1,list(p))

    assert c <= 2
    profiles = [p[::-1] for p in combinations_with_replacement(range(cap+1),N)
                if sum(p) == b]
    missed = [p for p in profiles if not reserve(p)]

    # Grow to t projected-independent directions. A j-flat in the
    # first five bits contains at most 2^j available sites.
    margins = []
    for j in range(c,t):
        A = b-7-4*j
        q,r = divmod(A,1 << j)
        margin = comb(A,2)-q*comb(1 << j,2)-comb(r,2)-2*(32-(1 << j))
        assert margin > 0
        margins.append(margin)

    # Now B spans the s-dimensional quotient. Take s independent
    # disjoint whole-pair switches there. Orient the other t switches
    # by multilinearity. Their combined even corrections span 2C4^5,
    # leaving y fixed. These gadgets select exactly ten terms.
    pool = b-4*t
    k = 8-a  # complementary length in the retained sequence: 18-a
    assert pool >= 13 and min(k,pool-k) >= 6
    # y affine rank six: no repair. Rank five: y satisfies L(y)=ell,
    # L having last coefficient one. Every whole pair has y=(0,beta).
    # If (m-s)*beta is odd, include one unused pair, reducing k by 2.
    if (m-s) % 2:
        assert m-2*s >= 1
        h = min(k-2,pool-(k-2))
        assert h >= 5 or (h == 4 and pool > 12)
    return (len(profiles),len(missed),missed[:1],pool,min(margins,default=None))

for m in range(6,12):
    for d in (3,4,5):
        if m > 1 << d or (d == 5 and m != 6):
            continue
        rows = [thin_test(m,d,a) for a in range(3)]
        print("m,d",m,d,"by cut 0,1,2: (tables,missed,first,pool,margin)",rows,flush=True)

# Exact unrestricted coefficients on four-free lifts with these thin cuts.
# No original 18-pair packing is possible: only a<=2 terms cross the
# last-bit hyperplane. No four-zero is possible either: first-five
# coordinates are binary and each first-five vector occurs <=3 times.
U = np.arange(4096, dtype=np.int64)
def pack(x,z):
    return sum(((x >> i) & 1) << (2*i) for i in range(5)) | (z << 10)

@lru_cache(None)
def pred(g):
    out = np.zeros(4096, dtype=np.int64)
    for i in range(6):
        out |= ((((U >> (2*i))-(g >> (2*i))) & 3) << (2*i))
    return out

def count(S):
    T = sum((sum((g >> (2*i)) & 3 for g in S) % 4) << (2*i)
            for i in range(6))
    dp = np.zeros((19,4096),dtype=np.int64)
    dp[0,0] = 1
    for g in S:
        dp[1:] += dp[:-1,pred(g)]
    assert dp[4,0] == 0 and int(dp[18].sum()) == comb(46,18) < 2**63
    return int(dp[18,T])

best = None
for d in (3,4):
    F = [0]+[1 << j for j in range(d)]
    order = F+[x for x in range(1 << d) if x not in F]
    vals = []
    for m in range(7,min(11,1 << d)+1):
        n = 46-2*m
        for a in range(3):
            for beta in (0,1):
                for nonlinear in (0,1):
                    O = [pack(x,int(x>=n-a)+2*int(nonlinear and x==0)) for x in range(n)]
                    B = order[:m]
                    S = O+[pack(x,0) for x in B]+[pack(x,2*beta) for x in B]
                    assert len(S) == 46
                    val = count(S)
                    vals.append(val)
                    key = (val,d,m,a,beta,nonlinear)
                    if best is None or key < best:
                        best = key
    print("nonpackable lifts rank",d,"cases",len(vals),"exact N18^T range",min(vals),max(vals))
print("minimum (N18^T,d,m,a,beta,nonlinear)",best)
```
