```python
from collections import Counter
from itertools import combinations
from math import comb

def D(R):
    X = [(r,c) for r in range(R) for c in range(R-r)]
    W = [(c,R-r-c) if r else (R-1-c,0) for r,c in X]
    P = Counter((0,j) for j in range(len(X)))
    P.subtract(W)
    for i,h in combinations(range(len(X)),2):
        r,c = X[i]
        v,b = X[h]
        s = W[i][0]+W[h][0]
        j = W[i][1]+W[h][1]
        P[s,j] += 1
        if r==v or (v==r+1 and c<b):
            s -= 1
        elif v==r+1 and c==b:
            s += R-v-b-1
            j -= R-v-b
        P[s,j+1] -= 1
    return {p:a for p,a in P.items() if a}

for R in (5,8,14):
    P = D(R)
    print("R =",R,"; positive and negative j at each s (j:abs(coefficient))")
    for s in reversed(range(2*R-2)):
        pos = [(j,a) for (h,j),a in sorted(P.items()) if h==s and a>0]
        neg = [(j,-a) for (h,j),a in sorted(P.items()) if h==s and a<0]
        print(s,pos,neg)

# Test a directional convex-order certificate independent of k.
# D(z,1) gives a known positive quotient in the z direction. Move every
# atom to j=0, then allocate one (1-t) to each vertical difference:
# D(z,t)=D(z,1)+(1-t)B(z,t),  B[s,j]=-sum_{b>j}D[s,b].
# If every B atom of negative weight can be matched to a positive atom
# with s_pos>=s_neg and j_pos<=j_neg, the remainder is positive for all k.
# For k>=1 it suffices to compare (s, j-s) instead.
from bisect import bisect_right,insort
for R in range(4,26):
    P = D(R)
    B = {}
    for s in range(2*R-2):
        v = 0
        for j in reversed(range(comb(R+1,2))):
            if v: B[s,j] = v
            v -= P.get((s,j),0)
    # Check actual dominance matching by a sweep, possible because s order
    # is total and later negative atoms can use any released positive atom.
    pool = []
    missing = 0
    failed = []
    for s in reversed(range(2*R-2)):
        for (h,j),v in B.items():
            if h==s and v>0:
                for _ in range(v): insort(pool,j-s)
        for (h,j),v in sorted(B.items()):
            if h==s and v<0:
                for _ in range(-v):
                    i = bisect_right(pool,j-s)-1
                    if i>=0: pool.pop(i)
                    else:
                        missing += 1
                        if len(failed)<4: failed.append((s,j))
    print("R, positive B mass, unmatched, first unmatched:",R,
          sum(max(0,v) for v in B.values()),missing,failed)
```
