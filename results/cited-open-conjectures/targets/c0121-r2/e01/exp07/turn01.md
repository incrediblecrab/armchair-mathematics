```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
from math import comb, prod
from fractions import Fraction

# Pack a z-polynomial into an integer. The coefficient bound is checked
# separately for every monomial, so integer multiplication is exact convolution.
W = 192
Z = 1 << W
MASK = Z - 1

@lru_cache(None)
def half(l, nB, K, kB):
    # A,B = 1,3 on the left or 6,8 on the right. Set c=1 (or f=1):
    # homogeneity recovers its exponent as -l-K-i-j.
    # After kB of the second terms have endpoint B, the half-product is
    # S^l U^(nB-kB) (1+z(b+1)/a)^(K-kB) (U+z)^kB,
    # S=(a+b+1)/(ab), U=(a+1)/b.
    h = defaultdict(int)
    for u in range(K-kB+1):
        for v in range(kB+1):
            w = comb(K-kB,u)*comb(kB,v) << (W*(u+v))
            for s in range(l+1):            # b's selected from (a+b+1)^l
                n = l-s+nB-v
                for r in range(u+1):        # b's selected from (b+1)^u
                    j = s+r-l-nB+v
                    m = w*comb(l,s)*comb(u,r)
                    for k in range(n+1):
                        h[k-l-u,j] += m*comb(n,k)
    return dict(h)

counts = Counter()
best = {}

def test(l,r,x,y,h,diag,K):
    # x=36 (B,A), y=18 (A,B), h=16 (A,A) or 38 (B,B).
    D = x+y+h
    assert 3**(l+r)*13**D < Z
    nL = x + (h if diag==38 else 0)
    nR = y + (h if diag==38 else 0)
    alloc = Counter()
    for i in range(min(x,K)+1):
        for j in range(min(y,K-i)+1):
            k = K-i-j
            if k<=h:
                alloc[i+(k if diag==38 else 0), j+(k if diag==38 else 0)] += (
                    comb(x,i)*comb(y,j)*comb(h,k))
    assert sum(alloc.values()) == comb(D,K)
    if not alloc:
        return
    slices = defaultdict(int)
    for (kl,kr),w in alloc.items():
        L,R = half(l,nL,K,kl), half(r,nR,K,kr)
        for ij,P in L.items():
            wP = w*P
            for mn,Q in R.items():
                slices[ij,mn] += wP*Q
    counts[K,"cases"] += 1
    counts[K,"slices"] += len(slices)
    for ((i,j),(m,n)),packed in slices.items():
        seq = []
        while packed:
            seq.append(packed & MASK)
            packed >>= W
        assert len(seq)<=2*K+1
        loc = (l,r,x,y,h,diag,K,(i,j,-l-K-i-j,m,n,-r-K-m-n),-D)
        down = False
        for a,b in zip(seq,seq[1:]):
            if down and b>a:
                print("UNIMODALITY FAILURE",loc,seq,flush=True)
                raise SystemExit
            down |= b<a
        for t,(a,b,c) in enumerate(zip(seq,seq[1:],seq[2:]),1):
            if a*c:
                counts[K,"triples"] += 1
                den,num = a*c,b*b
                if num<den:
                    print("LC FAILURE",loc,"q",t-D,seq,flush=True)
                    raise SystemExit
                old = best.get(K)
                if old is None or num*old[1]<den*old[0]:
                    best[K] = (num,den,loc,t-D,tuple(seq))

def run_case(l,r,x,y,h,diag):
    for K in (1,2):
        if K<=x+y+h:
            test(l,r,x,y,h,diag,K)

for l,r,x,y,h in product(range(7),repeat=5):
    if l+r+x+y+h<=6 and x+y+h:
        for diag in ((16,38) if h else (16,)):
            run_case(l,r,x,y,h,diag)

for l,r,x,y,h in [(0,0,1,14,2),(1,4,11,1,3),(4,1,2,13,1),
                   (6,2,3,1,12),(2,6,1,3,12),(5,4,9,2,5),
                   (3,7,2,9,3),(0,5,1,1,16),(5,0,1,16,1)]:
    for diag in (16,38):
        run_case(l,r,x,y,h,diag)

for K in (1,2):
    num,den,loc,q,seq = best[K]
    print("K",K,"cases",counts[K,"cases"],"nonzero slices",counts[K,"slices"],
          "two-positive-neighbor tests",counts[K,"triples"],
          "minimum b^2/(ac)",Fraction(num,den),"at",loc,"q",q,"sequence",seq)
```
