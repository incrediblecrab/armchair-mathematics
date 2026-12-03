```python
from math import comb
from fractions import Fraction
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# U=h3-h2, W=h3, t=q-U, L=h1, R=h4-h2.
# i=U-u, j=W-w. The two outer binomials are omitted from S.
def test(b,U,W,offsets):
    ls = np.array(offsets, dtype=object)
    prev2 = prev = None
    tested = rawfail = 0
    rawex = None
    for t in range(-min(U,W), b+1):
        q, d2 = t+U, t+W
        A = np.array([[C(q+L,U-i)*C(d2+i,i) for i in range(U+1)]
                      for L in offsets], dtype=object)
        D = np.array([[C(d2+R,W-j)*C(q+j,j) for R in offsets]
                      for j in range(W+1)], dtype=object)
        K = np.array([[C(b,t+i+j) for j in range(W+1)] for i in range(U+1)],
                     dtype=object)
        cur = (A @ K) @ D
        if prev2 is not None:
            den, num = prev2*cur, prev*prev
            tested += np.count_nonzero(den)
            bad = num < den
            rawfail += np.count_nonzero(bad)
            if rawex is None and np.any(bad):
                r,s = np.argwhere(bad)[0]
                rawex = (b,U,W,offsets[r],offsets[s],q-1,
                         (prev2[r,s],prev[r,s],cur[r,s]))
            # At center q-1, the bin(a,d1) curvature is
            # (d1+1)(a-d1+1)/(d1*(a-d1)), likewise for c.
            # Test the infimum over ALL admissible finite powers a,c.
            d1 = (ls+q-1)[:,None]
            d4 = (ls+d2-1)[None,:]
            badlim = (den>0) & (num*(d1+1)*(d4+1) < den*d1*d4)
            if np.any(badlim):
                r,s = np.argwhere(badlim)[0]
                L,R = offsets[r],offsets[s]
                x,y = q-1+L,d2-1+R
                S = (prev2[r,s],prev[r,s],cur[r,s])
                m = 1
                while True:
                    a,c = x+m,y+m
                    coeff = tuple(z*C(a,x+k)*C(c,y+k) for z,k in zip(S,(-1,0,1)))
                    if coeff[1]**2 < coeff[0]*coeff[2]:
                        H = (L,W-U,W,W-U+R)
                        h1,h2,h3,h4 = H
                        alpha = (-a-h2+h3,h1-h3,-b-h1+h2-h4,-c+h3,-h3+h4)
                        print("HIT powers, h, Laurent exponents 1..5, center x6, coefficients:",
                              (a,b,c),H,alpha,q-1,coeff,flush=True)
                        raise SystemExit
                    m *= 2
        prev2,prev = prev,cur
    return tested,rawfail,rawex

for b in [*range(11),16,32,64,128]:
    # L,R >= -b is necessary for nonempty support.
    offsets = (list(range(-b,11)) if b<=10 else
               sorted({-b,-b+1,-3*b//4,-b//2,-b//4,-4,-1,0,1,2,3,5,8,13,b//2,b}))
    offsets = sorted(set(offsets)|{25,100,1000,10**6})
    totals = [0,0]
    example = None
    for U in range(7):
        for W in range(U,7):  # swapping (U,L) with (W,R) just shifts the slice index
            n,f,e = test(b,U,W,offsets)
            totals[0] += n
            totals[1] += f
            example = example or e
    print("b, offset count, triples covering arbitrary a,c, raw-S failures, first raw failure:",
          b,len(offsets),*totals,example,flush=True)
print("All limiting curvature tests passed.")
```
